# A finite lower bound for central reciprocal subset sums

DCYYSOFT · 2026

Import `R61` and use `R61Finite.finiteCertificate` for the multiplicative result or `R61Finite.logBound` for the logarithmic form. Both are checked Lean theorems. All intermediate proof obligations have been discharged.

## Statement

Let $H$ be a finite set of $r\ge 3$ positive integers, each satisfying $M\le 2n$ and $n\le M$, where $M,L$ are integers with $0<M\le L$. Write $S(J)=\sum_{n\in J}1/n$. The hypothesis `Covers H L` means that for every natural number $k$ with

$$
 L S(H)\le 3k\le 2 L S(H)
$$

there exists a subset $J\subseteq H$ with $L S(J)=k$. These comparisons and equalities use exact rational arithmetic. No divisibility of $L$ by the members of $H$ is required.

There is a unique real $u>1$ satisfying $u^5=u+1$. The same $u$ works for all $H,M,L$. Put

$$
 B=u+u^{-2},\qquad c=(1-u^{-1})^2,\qquad
 d=\sum_{n\in H}(M/n-1)(2-M/n),\qquad m=B-cd/r.
$$

The finite certificate proves

$$
 0<m\le B,\qquad \lfloor L/M\rfloor\le u^3 m^r\le u^3 B^r.
$$

The division in `((L / M : ℕ) : ℝ)` takes place before the cast. In particular the logarithm below has positive argument. The second theorem gives

$$
 \log\lfloor L/M\rfloor\le 3\log u+r\log B-(c/B)d.
$$

This bounds the cardinality required for coverage from below. The penalty retains the contribution of weights strictly between 1 and 2. Coverage is a hypothesis. The formalization does not construct covering sets, establish asymptotic sharpness or a limiting distribution, or prove a descent statement.

## Proof map

| Module | Role |
| --- | --- |
| `R61Finite` | Definitions and precise goal types in namespace `R61Finite` |
| `R61Adapters` | Powerset expansion, endpoint factorization, labelled counting and integer rounding |
| `R61Roots` | `rootsExist` proves `RootsExist`, including a real $q$-th root above 1 for every positive integer $q$ |
| `R61Gap` | `pointGap` proves `PointGapGoal` by bounding geometric sums |
| `R61Refined` | `productBound` sums $\log t\le t-1$ for normalized positive factors. `refined` proves `RefinedGoal` for nonempty finite supports |
| `R61Bridge` | `bridge` proves `BridgeGoal` by clearing denominators with any positive common multiple $q$ |
| `R61Grid` | Picks one subset for each of $\lfloor L/M\rfloor$ consecutive targets, proves injectivity and specializes with $q=\prod_{n\in H} n$ |
| `R61` | Supplies the proved inputs to `strip`, `grid` and `closedGrid` and exports the two explicit inequalities |
| `R61Checks` | Declaration probes, boundary tests and a concrete application |
| `R61Audit` | Prints goal definitions, result signatures and axiom dependencies |

For the abstract count, $s$ is a finite set of labels with integer weights $q\le a_i\le 2q$. The family $F$ consists of distinct subsets $A$ of $s$ satisfying $3\sum_{i\in A}a_i\le \sum_{i\in s}a_i+3q$. Equal weights and equal sums are permitted. The basic bound allows empty $s$. The refinement averages the losses $(a_i/q-1)(2-a_i/q)$ over nonempty $s$. In the reciprocal application $a_n=M(q/n)$, so $a_n/q=M/n$ exactly.

The test $H=\{3,4,6\}$, $M=L=6$ has $S(H)=3/4$. The only required targets are $k=2,3$, witnessed by $\{3\}$ and $\{3,6\}$. The example applies `finiteCertificate` even though $4\nmid 6$. A separate check distinguishes the natural quotient $7/6$ from its real counterpart.

## Reproduction and evidence

The reference build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It rebuilt all ten local modules in a fresh output directory with warnings treated as errors. The build used existing compiled dependencies. It did not rebuild or independently certify those dependencies.

Run the following commands in this directory with Python 3, the specified Lean executable and the matching prebuilt Mathlib tree. Set `R61_MATHLIB` to the Mathlib root with `.lake/build/lib/lean` and prebuilt dependencies under `.lake/packages`. Set `R61_LEAN` to the compiler executable if it is not already on the search path.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B verify.py
```

The first command verifies the delivered files. The second checks the compiler version and the fingerprint of 8,716 Mathlib source and configuration files, sets a fresh module search path, compiles the local sources and checks the axiom output. It needs no dependency update. The temporary outputs are removed on exit. A successful run replaces the three logs, whose formatting and compiler platform line may vary across machines.

- [Build report](logs/build.txt) records ten successful compilations and the audit summary.
- [Declaration probes](logs/probes.txt) records the output of 30 lookups. Lean also checked 12 examples and the private coverage proof `sampleCovers`.
- [Axiom report](logs/axioms.txt) gives the formal statements and `#print axioms` output for all 19 public theorems. Each lists only `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or added axioms.

