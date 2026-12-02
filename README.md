# Erdős minimum overlap upper bound

冯恺睿（SII、同济大学）  
Kairui Feng (Shanghai Innovation Institute (SII) and Tongji University)

## 中文说明

构造把 `[-1,1]` 等分为 `1,204,224` 段，每段的高度为 `q[i]/10^16`。这些整数高度满足上下界和精确的总质量约束。重叠积分在相邻网格位移之间是仿射函数，最大值可在所有整数网格位移上求得。两套整数验证程序给出相同的精确分数，向上舍入到 18 位小数得到上界 **`0.380855635307967949`**。

证书以 gzip 压缩保存。解压后是小端序 64 位整数数组。下方命令可复算。这个构造沿用并改进 J. P. Samar 在 PR #494 报告的 301,056 段构造。 [上游比较](https://github.com/teorth/optimizationproblems/pull/494)

## Technical note

The exact upper bound for `C_1b` is

```text
11465887414327559871023694171670093721 / 30105600000000000000000000000000000000
<= 0.380855635307967949
```

The construction improves on the bound `0.3808556354252173767375…` recorded in the optimization constants table and the bound `0.3808556353079795291819…` proposed by J. P. Samar. The certificate refines Samar's 301,056-cell construction through this project's earlier 602,112-cell witness. [Optimization constants table](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Samar's certificate and comparison](https://github.com/teorth/optimizationproblems/pull/494)

## Certificate

[Integer heights](c1b_n1204224_v1.i64le.gz) are stored as a gzip-compressed array of `1204224` signed 64-bit little-endian integers with common denominator `10000000000000000`. The SHA-256 is `d9db4ebb00bd979294ee506309c1a0635aea90e07fb39dbd296c655a73cec0d9`.

Let `f` take height `q[i]/D` on cell `i` of a uniform partition of `[-1,1]` into `N` cells. Set `g=1-f` on the interval and extend both functions by zero. The heights satisfy `0 <= q[i] <= D` and `sum(q) = N*D/2`, so `f` has unit mass. On each interval between consecutive grid shifts the overlap integral is affine in the shift. At shift `2k/N` its value is `2*sum(q[i]*(D-q[i+k]))/(N*D^2)`, with the sum over cells whose indices are valid. The maximum is attained at grid shift `k = -220288`.

## Reproduction

The bundled C verifier and the independent Python verifier agreed on the complete integer convolution, the maximum and the exact fraction above. Each also re-summed the maximizing shift directly. Run these commands from the repository root. The Python verifier uses NumPy.

```bash
cc -O2 -std=c99 verify_ntt_crt.c -o /tmp/verify_ntt_crt
/tmp/verify_ntt_crt 1b c1b_n1204224_v1.i64le.gz 10000000000000000
python verify_1b_independent.py c1b_n1204224_v1.i64le.gz --D 10000000000000000
```

The search and verification tooling were developed with AI assistance.
