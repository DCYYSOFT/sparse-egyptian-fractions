# An explicit bound for gaps in Egyptian fractions

[English paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Expanded Lean statement](Verify.lean) · [Proof index](INDEX.md) · [Replay](REPLAY.md)

Let $h=26\cdot 2^{2800000}$ and $M_0=\lceil\exp(h^{10000h^2})\rceil$. For every $k\ge 2$ and every strictly increasing sequence of natural numbers $1<s_0<\cdots<s_{k-1}$ with real reciprocal sum one, the following implication holds.

$$
s_{k-1}\ge M_0\quad\Longrightarrow\quad
\max_{0\le i<k-1}(s_{i+1}-s_i)\ge 3.
$$

The threshold includes equality. This is an unconditional large-denominator case of [Erdős problem 287](https://www.erdosproblems.com/287). The proof leaves the range below this threshold open and gives no practical enumeration of that range.

The argument constructs consecutive integers with large prime divisors. A weighted Fourier inequality detects prime values on linked groups of affine forms. The proof uses explicit estimates for primes and ordered products of primes in progressions, a lattice calculation for the marked moments and a separate estimate for two long divisor squares on the integer grid.

## Formal statement and verification

[Explicit.explicit_gap](Explicit/Conclusion.lean) proves [Explicit.Goal](Explicit/Statement.lean). The sole added hypothesis in the [original statement](statement.txt) is the inclusive lower bound on the last denominator. [Verification.exact_statement](Verify.lean) defines the threshold separately and restates all quantifiers and the maximum over consecutive gaps. The enormous constants are represented symbolically.

The recorded clean build compiled 764 modules here and 244 modules from [the earlier development](../large-denominator-gaps/). It used Lean 4.36.0 and the Mathlib revision in [lakefile.toml](lakefile.toml). Two independent Lean imports checked the theorem and the axiom reports. Both final statements depend only on the standard axioms **propext**, **Classical.choice** and **Quot.sound**. All 748 distinct declarations in [the audit](audit.lean) passed the same allowed-set check. Compiler warnings in 23 modules did not prevent compilation.

- [Build and independent imports](verification/rebuild.log)
- [Source hashes for both module trees](verification/sources.sha256)
- [Statement and audit checks](verification/check.log)
- [Distribution hashes](SHA256SUMS)

Follow [REPLAY.md](REPLAY.md) from a checkout containing both sibling directories. The paper builds with `tectonic main.tex` in [paper](paper/). The PDF hash identifies this particular build. Timestamps and tool versions can affect the PDF bytes.

## Authorship

DCYYSOFT. OpenAI Codex provided substantial assistance with mathematical derivations, Lean formalization, verification and writing. The kernel checks concern the formal theorem and its proof.
