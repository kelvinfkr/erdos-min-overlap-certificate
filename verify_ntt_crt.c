#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

/*
 * Zero-float C99 3-prime 59-bit NTT + 192-bit Garner CRT + direct O(N)
 * deciding-knot verifier for Terence Tao's teorth/optimizationproblems:
 *   - 1b: Erdos minimum overlap constant (M_2)
 *   - 1d: Signed third autocorrelation constant (C_3)
 *
 * ZERO floating-point types or operations anywhere in this program.
 */

typedef unsigned __int128 u128;
typedef __int128 i128;

/* Three 59-bit NTT primes with 2^27 | (p_i - 1), P = p0*p1*p2 ~ 1.916e53 (177 bits) */
static const uint64_t NTT_P[3] = {
    576460748142673921ULL,
    576460746800496641ULL,
    576460736868384769ULL
};
static const uint64_t NTT_G[3] = { 11ULL, 3ULL, 13ULL };

/* ---------------- 256-bit unsigned integer arithmetic (4 x uint64_t) ---------------- */
typedef struct {
    uint64_t w[4]; /* little-endian limbs */
} u256;

static inline u256 u256_zero(void) {
    u256 r = {{0, 0, 0, 0}};
    return r;
}

static inline u256 u256_from_u64(uint64_t x) {
    u256 r = {{x, 0, 0, 0}};
    return r;
}

static inline u256 u256_from_u128(u128 x) {
    u256 r = {{(uint64_t)x, (uint64_t)(x >> 64), 0, 0}};
    return r;
}

static inline int u256_cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static inline bool u256_is_zero(u256 a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0;
}

static inline u256 u256_add(u256 a, u256 b) {
    u256 r;
    u128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        u128 s = (u128)a.w[i] + b.w[i] + carry;
        r.w[i] = (uint64_t)s;
        carry = s >> 64;
    }
    return r;
}

static inline u256 u256_sub(u256 a, u256 b) {
    u256 r;
    u128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        u128 ai = a.w[i];
        u128 bi = (u128)b.w[i] + borrow;
        if (ai >= bi) {
            r.w[i] = (uint64_t)(ai - bi);
            borrow = 0;
        } else {
            r.w[i] = (uint64_t)((((u128)1 << 64) + ai) - bi);
            borrow = 1;
        }
    }
    return r;
}

static inline u256 u256_mul_u64(u256 a, uint64_t b) {
    u256 r;
    u128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        u128 p = (u128)a.w[i] * b + carry;
        r.w[i] = (uint64_t)p;
        carry = p >> 64;
    }
    return r;
}

static inline u256 u256_mul(u256 a, u256 b) {
    u256 r = u256_zero();
    for (int i = 0; i < 4; ++i) {
        u128 carry = 0;
        for (int j = 0; j + i < 4; ++j) {
            u128 p = (u128)a.w[i] * b.w[j] + r.w[i + j] + carry;
            r.w[i + j] = (uint64_t)p;
            carry = p >> 64;
        }
    }
    return r;
}

static inline u256 u256_shr1(u256 a) {
    u256 r;
    r.w[0] = (a.w[0] >> 1) | (a.w[1] << 63);
    r.w[1] = (a.w[1] >> 1) | (a.w[2] << 63);
    r.w[2] = (a.w[2] >> 1) | (a.w[3] << 63);
    r.w[3] = (a.w[3] >> 1);
    return r;
}

static inline u256 u256_shl1(u256 a) {
    u256 r;
    r.w[3] = (a.w[3] << 1) | (a.w[2] >> 63);
    r.w[2] = (a.w[2] << 1) | (a.w[1] >> 63);
    r.w[1] = (a.w[1] << 1) | (a.w[0] >> 63);
    r.w[0] = (a.w[0] << 1);
    return r;
}

static void u256_divmod(u256 num, u256 den, u256 *quot_out, u256 *rem_out) {
    u256 q = u256_zero();
    u256 r = u256_zero();
    for (int bit = 255; bit >= 0; --bit) {
        r = u256_shl1(r);
        uint64_t b = (num.w[bit >> 6] >> (bit & 63)) & 1ULL;
        r.w[0] |= b;
        if (u256_cmp(r, den) >= 0) {
            r = u256_sub(r, den);
            q.w[bit >> 6] |= (1ULL << (bit & 63));
        }
    }
    if (quot_out) *quot_out = q;
    if (rem_out) *rem_out = r;
}

static uint64_t u256_divmod_u64(u256 a, uint64_t d, u256 *q_out) {
    u256 q = u256_zero();
    u128 rem = 0;
    for (int i = 3; i >= 0; --i) {
        u128 cur = (rem << 64) | a.w[i];
        q.w[i] = (uint64_t)(cur / d);
        rem = cur % d;
    }
    if (q_out) *q_out = q;
    return (uint64_t)rem;
}

static u256 u256_gcd(u256 a, u256 b) {
    while (!u256_is_zero(b)) {
        u256 r;
        u256_divmod(a, b, NULL, &r);
        a = b;
        b = r;
    }
    return a;
}

static void u256_to_dec(u256 a, char *buf, size_t bufsz) {
    char tmp[100];
    int len = 0;
    if (u256_is_zero(a)) {
        snprintf(buf, bufsz, "0");
        return;
    }
    while (!u256_is_zero(a)) {
        uint64_t rem = u256_divmod_u64(a, 1000000000ULL, &a);
        if (!u256_is_zero(a)) {
            for (int i = 0; i < 9; ++i) {
                tmp[len++] = (char)('0' + (rem % 10));
                rem /= 10;
            }
        } else {
            while (rem > 0) {
                tmp[len++] = (char)('0' + (rem % 10));
                rem /= 10;
            }
        }
    }
    size_t pos = 0;
    for (int i = len - 1; i >= 0 && pos + 1 < bufsz; --i) {
        buf[pos++] = tmp[i];
    }
    buf[pos] = '\0';
}

/* Format num/den rounded UP to `ndigits` decimal places (exact integer long division) */
static void format_ceil_decimal(u256 num, u256 den, int ndigits, char *buf, size_t bufsz) {
    u256 int_part, rem;
    u256_divmod(num, den, &int_part, &rem);
    int digits[64];
    if (ndigits > 40) ndigits = 40;
    for (int i = 0; i < ndigits; ++i) {
        u256 r10 = u256_mul_u64(rem, 10ULL);
        u256 q;
        u256_divmod(r10, den, &q, &rem);
        digits[i] = (int)q.w[0];
    }
    if (!u256_is_zero(rem)) {
        int carry = 1;
        for (int i = ndigits - 1; i >= 0 && carry; --i) {
            digits[i] += carry;
            if (digits[i] >= 10) {
                digits[i] = 0;
                carry = 1;
            } else {
                carry = 0;
            }
        }
        if (carry) {
            int_part = u256_add(int_part, u256_from_u64(1ULL));
        }
    }
    char ibuf[100];
    u256_to_dec(int_part, ibuf, sizeof(ibuf));
    size_t pos = (size_t)snprintf(buf, bufsz, "%s.", ibuf);
    for (int i = 0; i < ndigits && pos + 1 < bufsz; ++i) {
        buf[pos++] = (char)('0' + digits[i]);
    }
    buf[pos] = '\0';
}

/* ---------------- Modular arithmetic & Radix-2 Iterative NTT ---------------- */
static inline uint64_t mod_add(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return s >= p ? s - p : s;
}

static inline uint64_t mod_sub(uint64_t a, uint64_t b, uint64_t p) {
    return a >= b ? a - b : a + p - b;
}

static inline uint64_t mod_mul(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((u128)a * b) % p);
}

static uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t p) {
    uint64_t res = 1ULL;
    base %= p;
    while (exp > 0) {
        if (exp & 1ULL) res = mod_mul(res, base, p);
        base = mod_mul(base, base, p);
        exp >>= 1;
    }
    return res;
}

static void ntt(uint64_t *a, size_t n, uint64_t p, uint64_t g, bool invert) {
    /* Bit-reversal permutation */
    for (size_t i = 1, j = 0; i < n; ++i) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            uint64_t tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
    }
    for (size_t len = 2; len <= n; len <<= 1) {
        uint64_t wlen = mod_pow(g, (p - 1) / len, p);
        if (invert) wlen = mod_pow(wlen, p - 2, p);
        size_t half = len >> 1;
        for (size_t i = 0; i < n; i += len) {
            uint64_t w = 1ULL;
            for (size_t j = 0; j < half; ++j) {
                uint64_t u = a[i + j];
                uint64_t v = mod_mul(a[i + j + half], w, p);
                a[i + j] = mod_add(u, v, p);
                a[i + j + half] = mod_sub(u, v, p);
                w = mod_mul(w, wlen, p);
            }
        }
    }
    if (invert) {
        uint64_t inv_n = mod_pow((uint64_t)n, p - 2, p);
        for (size_t i = 0; i < n; ++i) {
            a[i] = mod_mul(a[i], inv_n, p);
        }
    }
}

/* ---------------- 3-prime Garner CRT -> u256 ---------------- */
typedef struct {
    uint64_t inv_p0_mod_p1;
    uint64_t inv_p0p1_mod_p2;
    u128 p0p1;
    u256 P;
    u256 half_P;
} crt_ctx;

static crt_ctx make_crt_ctx(void) {
    crt_ctx ctx;
    uint64_t p0 = NTT_P[0], p1 = NTT_P[1], p2 = NTT_P[2];
    ctx.inv_p0_mod_p1 = mod_pow(p0 % p1, p1 - 2, p1);
    uint64_t p0p1_mod_p2 = mod_mul(p0 % p2, p1 % p2, p2);
    ctx.inv_p0p1_mod_p2 = mod_pow(p0p1_mod_p2, p2 - 2, p2);
    ctx.p0p1 = (u128)p0 * p1;
    ctx.P = u256_mul_u64(u256_from_u128(ctx.p0p1), p2);
    ctx.half_P = u256_shr1(ctx.P);
    return ctx;
}

static inline u256 crt_reconstruct(const crt_ctx *ctx, uint64_t r0, uint64_t r1, uint64_t r2) {
    uint64_t p0 = NTT_P[0], p1 = NTT_P[1], p2 = NTT_P[2];
    uint64_t t1 = mod_mul(mod_sub(r1, r0 % p1, p1), ctx->inv_p0_mod_p1, p1);
    u128 x12 = (u128)r0 + (u128)t1 * p0;
    uint64_t x12_mod_p2 = (uint64_t)(x12 % p2);
    uint64_t t2 = mod_mul(mod_sub(r2, x12_mod_p2, p2), ctx->inv_p0p1_mod_p2, p2);
    u256 term2 = u256_mul_u64(u256_from_u128(ctx->p0p1), t2);
    return u256_add(u256_from_u128(x12), term2);
}

/* Signed magnitude |x| from balanced residue mod P */
static inline u256 crt_signed_abs(const crt_ctx *ctx, u256 val, bool *is_neg) {
    if (u256_cmp(val, ctx->half_P) > 0) {
        if (is_neg) *is_neg = true;
        return u256_sub(ctx->P, val);
    } else {
        if (is_neg) *is_neg = false;
        return val;
    }
}

/* ---------------- File loading (.i64le, .i64le.gz, or .txt) ---------------- */
static bool ends_with(const char *s, const char *suf) {
    size_t sl = strlen(s), fl = strlen(suf);
    return sl >= fl && strcmp(s + sl - fl, suf) == 0;
}

static int64_t *load_i64_array(const char *path, size_t *n_out) {
    if (ends_with(path, ".txt")) {
        FILE *f = fopen(path, "r");
        if (!f) { perror("fopen"); return NULL; }
        size_t cap = 4096, n = 0;
        int64_t *arr = (int64_t *)malloc(cap * sizeof(int64_t));
        if (!arr) { fclose(f); return NULL; }
        int64_t v;
        while (fscanf(f, "%" SCNd64, &v) == 1) {
            if (n == cap) {
                cap *= 2;
                int64_t *tmp = (int64_t *)realloc(arr, cap * sizeof(int64_t));
                if (!tmp) { free(arr); fclose(f); return NULL; }
                arr = tmp;
            }
            arr[n++] = v;
        }
        fclose(f);
        *n_out = n;
        return arr;
    }
    if (ends_with(path, ".i64le.gz") || ends_with(path, ".gz")) {
        int pipefd[2];
        if (pipe(pipefd) != 0) { perror("pipe"); return NULL; }
        pid_t pid = fork();
        if (pid < 0) { perror("fork"); close(pipefd[0]); close(pipefd[1]); return NULL; }
        if (pid == 0) {
            close(pipefd[0]);
            dup2(pipefd[1], STDOUT_FILENO);
            close(pipefd[1]);
            execlp("gzip", "gzip", "-dc", path, (char *)NULL);
            _exit(127);
        }
        close(pipefd[1]);
        size_t cap = 65536, bytes = 0;
        uint8_t *buf = (uint8_t *)malloc(cap);
        if (!buf) { close(pipefd[0]); waitpid(pid, NULL, 0); return NULL; }
        for (;;) {
            if (bytes + 65536 > cap) {
                cap *= 2;
                uint8_t *tmp = (uint8_t *)realloc(buf, cap);
                if (!tmp) { free(buf); close(pipefd[0]); waitpid(pid, NULL, 0); return NULL; }
                buf = tmp;
            }
            ssize_t r = read(pipefd[0], buf + bytes, cap - bytes);
            if (r < 0) {
                if (errno == EINTR) continue;
                free(buf); close(pipefd[0]); waitpid(pid, NULL, 0); return NULL;
            }
            if (r == 0) break;
            bytes += (size_t)r;
        }
        close(pipefd[0]);
        int status = 0;
        waitpid(pid, &status, 0);
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0 || (bytes % 8) != 0) {
            free(buf);
            return NULL;
        }
        *n_out = bytes / 8;
        return (int64_t *)buf;
    }
    /* Raw .i64le */
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); return NULL; }
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz <= 0 || (sz % 8) != 0) { fclose(f); return NULL; }
    rewind(f);
    int64_t *arr = (int64_t *)malloc((size_t)sz);
    if (!arr) { fclose(f); return NULL; }
    if (fread(arr, 1, (size_t)sz, f) != (size_t)sz) { free(arr); fclose(f); return NULL; }
    fclose(f);
    *n_out = (size_t)sz / 8;
    return arr;
}

static size_t next_pow2(size_t x) {
    size_t p = 1;
    while (p < x) p <<= 1;
    return p;
}

/* ---------------- Mode 1b: Erdos Minimum Overlap ---------------- */
static int verify_1b(const int64_t *q, size_t N, int64_t D) {
    if (N == 0 || (N % 2) != 0 || D <= 0) {
        fprintf(stderr, "ERROR: 1b requires even N > 0 and D > 0\n");
        return 1;
    }
    u128 sum_q = 0;
    for (size_t i = 0; i < N; ++i) {
        if (q[i] < 0 || q[i] > D) {
            fprintf(stderr, "ERROR: 1b out-of-range q[%zu] = %" PRId64 " (D=%" PRId64 ")\n", i, q[i], D);
            return 1;
        }
        sum_q += (uint64_t)q[i];
    }
    u128 target_sum = (u128)(N / 2) * (uint64_t)D;
    if (sum_q != target_sum) {
        fprintf(stderr, "ERROR: 1b mass constraint failed (sum_q != (N/2)*D)\n");
        return 1;
    }

    size_t conv_len = 2 * N - 1;
    size_t ntt_len = next_pow2(conv_len);
    if (ntt_len > (1ULL << 27)) {
        fprintf(stderr, "ERROR: ntt_len %zu exceeds 2^27\n", ntt_len);
        return 1;
    }

    uint64_t *res[3] = {NULL, NULL, NULL};
    uint64_t *fa = (uint64_t *)malloc(ntt_len * sizeof(uint64_t));
    uint64_t *fb = (uint64_t *)malloc(ntt_len * sizeof(uint64_t));
    if (!fa || !fb) { fprintf(stderr, "OOM\n"); return 1; }

    for (int k = 0; k < 3; ++k) {
        uint64_t p = NTT_P[k], g = NTT_G[k];
        memset(fa, 0, ntt_len * sizeof(uint64_t));
        memset(fb, 0, ntt_len * sizeof(uint64_t));
        for (size_t i = 0; i < N; ++i) {
            fa[i] = (uint64_t)q[i] % p;
            fb[i] = (uint64_t)(D - q[N - 1 - i]) % p;
        }
        ntt(fa, ntt_len, p, g, false);
        ntt(fb, ntt_len, p, g, false);
        for (size_t i = 0; i < ntt_len; ++i) {
            fa[i] = mod_mul(fa[i], fb[i], p);
        }
        ntt(fa, ntt_len, p, g, true);
        res[k] = (uint64_t *)malloc(conv_len * sizeof(uint64_t));
        if (!res[k]) { fprintf(stderr, "OOM\n"); return 1; }
        memcpy(res[k], fa, conv_len * sizeof(uint64_t));
    }
    free(fa);
    free(fb);

    crt_ctx ctx = make_crt_ctx();
    u256 max_val = u256_zero();
    size_t best_m = 0;
    for (size_t m = 0; m < conv_len; ++m) {
        u256 v = crt_reconstruct(&ctx, res[0][m], res[1][m], res[2][m]);
        if (u256_cmp(v, max_val) > 0) {
            max_val = v;
            best_m = m;
        }
    }
    for (int k = 0; k < 3; ++k) free(res[k]);

    /* Direct O(N) check at deciding knot best_m */
    u256 direct = u256_zero();
    size_t i_start = (best_m >= N) ? (best_m - (N - 1)) : 0;
    size_t i_end = (best_m < N) ? best_m : (N - 1);
    for (size_t i = i_start; i <= i_end; ++i) {
        size_t j = best_m - i;
        u128 prod = (u128)(uint64_t)q[i] * (uint64_t)(D - q[N - 1 - j]);
        direct = u256_add(direct, u256_from_u128(prod));
    }
    bool direct_ok = (u256_cmp(direct, max_val) == 0);
    if (!direct_ok) {
        fprintf(stderr, "ERROR: 1b direct O(N) knot check mismatch!\n");
        return 1;
    }

    /* Exact rational: (2 * max_val) / (N * D^2) = max_val / ((N/2) * D^2) */
    u256 num = max_val;
    u256 den = u256_mul_u64(u256_from_u128((u128)(uint64_t)D * (uint64_t)D), (uint64_t)(N / 2));
    u256 g = u256_gcd(num, den);
    u256 rnum, rden;
    u256_divmod(num, g, &rnum, NULL);
    u256_divmod(den, g, &rden, NULL);

    char num_s[100], den_s[100], dec_s[128];
    u256_to_dec(rnum, num_s, sizeof(num_s));
    u256_to_dec(rden, den_s, sizeof(den_s));
    format_ceil_decimal(rnum, rden, 18, dec_s, sizeof(dec_s));

    int64_t shift_k = (int64_t)(N - 1) - (int64_t)best_m;
    printf("{\"problem_id\":\"1b\",\"N\":%zu,\"D\":%" PRId64 ",\"deciding_knot\":%zu,\"shift_k\":%" PRId64
           ",\"direct_knot_match\":true,\"exact_num\":\"%s\",\"exact_den\":\"%s\",\"exact_bound_conservative\":\"%s\",\"pass\":true}\n",
           N, D, best_m, shift_k, num_s, den_s, dec_s);
    return 0;
}

/* ---------------- Mode 1d: Signed Third Autocorrelation ---------------- */
static int verify_1d(const int64_t *v, size_t N) {
    if (N == 0) {
        fprintf(stderr, "ERROR: 1d requires N > 0\n");
        return 1;
    }
    i128 sum_v = 0;
    for (size_t i = 0; i < N; ++i) {
        sum_v += (i128)v[i];
    }
    if (sum_v == 0) {
        fprintf(stderr, "ERROR: 1d requires sum(v) != 0\n");
        return 1;
    }
    u128 abs_sum = (sum_v < 0) ? (u128)(-sum_v) : (u128)sum_v;

    size_t conv_len = 2 * N - 1;
    size_t ntt_len = next_pow2(conv_len);
    if (ntt_len > (1ULL << 27)) {
        fprintf(stderr, "ERROR: ntt_len %zu exceeds 2^27\n", ntt_len);
        return 1;
    }

    uint64_t *res[3] = {NULL, NULL, NULL};
    uint64_t *fa = (uint64_t *)malloc(ntt_len * sizeof(uint64_t));
    if (!fa) { fprintf(stderr, "OOM\n"); return 1; }

    for (int k = 0; k < 3; ++k) {
        uint64_t p = NTT_P[k], g = NTT_G[k];
        memset(fa, 0, ntt_len * sizeof(uint64_t));
        for (size_t i = 0; i < N; ++i) {
            int64_t xi = v[i];
            if (xi >= 0) {
                fa[i] = (uint64_t)xi % p;
            } else {
                uint64_t ax = (uint64_t)(-(i128)xi) % p;
                fa[i] = (ax == 0) ? 0ULL : (p - ax);
            }
        }
        ntt(fa, ntt_len, p, g, false);
        for (size_t i = 0; i < ntt_len; ++i) {
            fa[i] = mod_mul(fa[i], fa[i], p);
        }
        ntt(fa, ntt_len, p, g, true);
        res[k] = (uint64_t *)malloc(conv_len * sizeof(uint64_t));
        if (!res[k]) { fprintf(stderr, "OOM\n"); return 1; }
        memcpy(res[k], fa, conv_len * sizeof(uint64_t));
    }
    free(fa);

    crt_ctx ctx = make_crt_ctx();
    u256 max_abs = u256_zero();
    size_t best_m = 0;
    bool best_neg = false;
    for (size_t m = 0; m < conv_len; ++m) {
        u256 raw = crt_reconstruct(&ctx, res[0][m], res[1][m], res[2][m]);
        bool is_neg = false;
        u256 mag = crt_signed_abs(&ctx, raw, &is_neg);
        if (u256_cmp(mag, max_abs) > 0) {
            max_abs = mag;
            best_m = m;
            best_neg = is_neg;
        }
    }
    for (int k = 0; k < 3; ++k) free(res[k]);

    /* Direct O(N) signed check at deciding knot best_m */
    u256 pos_sum = u256_zero(), neg_sum = u256_zero();
    size_t i_start = (best_m >= N) ? (best_m - (N - 1)) : 0;
    size_t i_end = (best_m < N) ? best_m : (N - 1);
    for (size_t i = i_start; i <= i_end; ++i) {
        size_t j = best_m - i;
        i128 prod = (i128)v[i] * (i128)v[j];
        if (prod >= 0) {
            pos_sum = u256_add(pos_sum, u256_from_u128((u128)prod));
        } else {
            neg_sum = u256_add(neg_sum, u256_from_u128((u128)(-prod)));
        }
    }
    bool direct_neg = false;
    u256 direct_abs;
    if (u256_cmp(pos_sum, neg_sum) >= 0) {
        direct_neg = false;
        direct_abs = u256_sub(pos_sum, neg_sum);
    } else {
        direct_neg = true;
        direct_abs = u256_sub(neg_sum, pos_sum);
    }
    if (u256_cmp(direct_abs, max_abs) != 0 || direct_neg != best_neg) {
        fprintf(stderr, "ERROR: 1d direct O(N) knot check mismatch!\n");
        return 1;
    }

    /* Exact rational: (2 * N * max_abs) / (sum_v^2) */
    u256 num = u256_mul_u64(max_abs, (uint64_t)(2 * N));
    u256 s_u256 = u256_from_u128(abs_sum);
    u256 den = u256_mul(s_u256, s_u256);
    u256 g = u256_gcd(num, den);
    u256 rnum, rden;
    u256_divmod(num, g, &rnum, NULL);
    u256_divmod(den, g, &rden, NULL);

    char num_s[100], den_s[100], dec_s[128];
    u256_to_dec(rnum, num_s, sizeof(num_s));
    u256_to_dec(rden, den_s, sizeof(den_s));
    format_ceil_decimal(rnum, rden, 18, dec_s, sizeof(dec_s));

    printf("{\"problem_id\":\"1d\",\"N\":%zu,\"deciding_knot\":%zu,\"deciding_sign\":%d"
           ",\"direct_knot_match\":true,\"exact_num\":\"%s\",\"exact_den\":\"%s\",\"exact_bound_conservative\":\"%s\",\"pass\":true}\n",
           N, best_m, best_neg ? -1 : 1, num_s, den_s, dec_s);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage:\n  %s 1b <file(.i64le|.i64le.gz|.txt)> <D>\n  %s 1d <file(.i64le|.i64le.gz|.txt)>\n",
                argv[0], argv[0]);
        return 2;
    }
    const char *mode = argv[1];
    const char *path = argv[2];
    size_t N = 0;
    int64_t *arr = load_i64_array(path, &N);
    if (!arr || N == 0) {
        fprintf(stderr, "ERROR: failed to load %s\n", path);
        free(arr);
        return 1;
    }
    int rc = 1;
    if (strcmp(mode, "1b") == 0) {
        if (argc < 4) {
            fprintf(stderr, "ERROR: 1b requires <D>\n");
            free(arr);
            return 2;
        }
        int64_t D = strtoll(argv[3], NULL, 10);
        rc = verify_1b(arr, N, D);
    } else if (strcmp(mode, "1d") == 0) {
        rc = verify_1d(arr, N);
    } else {
        fprintf(stderr, "ERROR: unknown mode '%s' (expected 1b or 1d)\n", mode);
        rc = 2;
    }
    free(arr);
    return rc;
}
