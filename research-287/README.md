# Erdős #287: finite certificates and a descent problem

**DCYYSOFT · Research notes · 16 December 2026** · [中文](README.zh-CN.md)

Let $1<a_1<\cdots<a_k=M$ be integers, $k\ge2$, with $\sum_i 1/a_i=1$.
[Problem 287](https://www.erdosproblems.com/287) asks whether some successive difference is at least three. The example $2,3,6$ shows why three is sharp if the answer is yes.

**The general question remains unresolved by this work.** This directory includes a reproducible finite result and a guide to the larger research programme. The labels R61, R78 and so on identify experiments.

## A result you can check

For every maximum denominator through $5(652524325\cdot 2^{1068}+1)-1$, inclusive, the answer is yes. Run this from the directory containing this README with Python 3.10 or later. No downloads or third-party packages are required.

```sh
python3 -B certificate/verify.py
```

The last line should read `decimal digits 332`. Check the exit status as well. The verifier checks the endpoint exactly. See the [proof](certificate/README.md), [817 rows](certificate/cover.txt) and [expected output](certificate/check.txt).

The key step is short. Suppose $p\ge29$ and $2p+1$ are prime. For $2p+1\le M<5p$, multiplying the unit equation by $12p$ and reducing modulo $p$ shows that no multiple of $p$ can occur. A nonempty selection would give a sum of distinct entries from $12,6,4,3$, strictly between zero and $p$. The same exclusion applies to $2p+1$. The first term cannot exceed $2p$, since the available harmonic sum would then be less than $\log(5/2)<1$. Thus the sequence has to cross two adjacent omissions. The table joins such intervals, starting from a separate check for small maxima.

## What the other results establish

| Result | Evidence and limits |
| --- | --- |
| Extended finite interval | [R78 extension through row 3290](../erdos-287/R78-extension/) proves the inclusive bound $\lfloor 2e\cdot20049282206614643039^{127}\rfloor$ (2,453 digits). |
| Larger finite interval | [R78 Lean proof and reproduction](../erdos-287/R78/) through $\lfloor 2e\cdot5481495030379787^{127}\rfloor$, inclusive, at row 2248. [Verification record](../erdos-287/R78/verification/). The Python certificate above covers a smaller range independently. |
| Sparse Egyptian fractions | A paper construction covers a central interval of a rational grid. The finite Lean inequalities assume this coverage. See [the preprint and finite development](https://github.com/DCYYSOFT/sparse-egyptian-fractions). |
| Large maxima | The R71 finite Lean core checks combinatorics and arithmetic. The analytic tail uses additional paper arguments. Later estimates still leave an enormous gap above the finite range. |
| Descent | [The descent note](descent.md) explains the remaining simultaneous constraints and a test for one special family. These are working-paper results under stated hypotheses. |

Prepared with AI assistance. Internal non-author checks are project reviews. No claim of publication priority or independent external peer review is made. The finite verifier uses exact integer and rational arithmetic. Its correctness relies on the argument and implementation above.
