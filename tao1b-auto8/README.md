# Exact upper bound for the Erdős minimum overlap constant

Kairui Feng (SII; Tongji University), 5 December 2026.

The gzip archive contains 2,408,448 signed little-endian 64-bit integers. On an equal partition of [−1, 1], set the height of the step function to each integer divided by 10¹⁸. Take the complementary function on [−1, 1] and extend both functions by zero. The overlap is affine between grid shifts, so the maximum over all grid shifts is the continuum maximum.

The exact maximum is

```text
28664718063427003272977060178822533352377/75264000000000000000000000000000000000000
```

Rounding upward gives 0.380855629031502489. The archive SHA-256 is `b8a792bd6e99e391babcc16a325b04af752eadc42724ebfec8b1c2a230a90358`.

Replay from the repository root.

```sh
cc -O2 -std=c99 verify_ntt_crt.c -o /tmp/verify_c1b_auto8
/tmp/verify_c1b_auto8 1b tao1b-auto8/c1b_n2408448_lp_auto8.i64le.gz 1000000000000000000
```

The result reports `pass: true` and the unique signed cell lag +780,144 for the complementary profile evaluated at t+s. The construction refines Samar’s published [Sam2026h witness](https://github.com/jsamar/erdos-min-overlap-record/tree/c56ab808d892899b509e1dbc20d689277c01aa3e/c1b_1204224). The search, verification and preparation used AI assistance.
