# Large prime factors of consecutive integers and gaps in Egyptian fractions

**DCYYSOFT** · [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean statements](Statements.lean) · [Proof](LargeGaps/Conclusion.lean) · [Source index](INDEX.md)

For every real $c>8/3$ there is a constant $C>1$ such that, for every $\varepsilon>0$ and all sufficiently large integers $N$, at least $N^{1-\varepsilon}$ integers $x$ in $[N,cN-1]$ have the following property. Each of $x$ and $x+1$ has a prime divisor at least $N/C$. The same $C$ works for all $\varepsilon$.

**Consequence for [Erdős problem 287](https://www.erdosproblems.com/287).** There is an absolute $M_0$ such that every strictly increasing list of at least two integers greater than one with real reciprocal sum one and last denominator at least $M_0$ has a consecutive gap of at least three. The proof gives no numerical value for $M_0$. It does not settle the unrestricted question or establish overlap with a finite verification.

## What Lean proves

Both results are unconditional. The names in the namespace `LargeGaps` are `consecutive_large_factors` and `large_denominator_gaps`. The propositions are defined in [Reduction](LargeGaps/Reduction.lean). [Statements.lean](Statements.lean) imports the final module alone and checks both types in expanded form. Compare [the original problem](statement.txt) with the second example. Only the outer existential quantifier and a lower bound on the final term have been added.

| Paper | Main formal steps |
| --- | --- |
| 1. Arithmetic reduction | [Obstruction](LargeGaps/Obstruction.lean), [Reduction](LargeGaps/Reduction.lean) |
| 2. Encoding adjacent integers | [Placement](LargeGaps/Placement.lean), [Geometry](LargeGaps/Geometry.lean) |
| 3–4. Divisor weights and energy | [Ordinary](LargeGaps/Ordinary.lean), [Growth](LargeGaps/Growth.lean), [Design](LargeGaps/Design.lean) |
| 5–6. Collisions and joint estimate | [Trilinear](LargeGaps/Trilinear.lean), [TotalError](LargeGaps/TotalError.lean), [Joint](LargeGaps/Joint.lean) |
| 7–9. Moments and extraction | [TwoInputs](LargeGaps/TwoInputs.lean), [Establish](LargeGaps/Establish.lean), [Passage](LargeGaps/Passage.lean), [Conclusion](LargeGaps/Conclusion.lean) |
| Appendix A. Single-prime estimate | [UniformMean](LargeGaps/UniformMean.lean), [FixedProbe](LargeGaps/FixedProbe.lean), [PhaseEstimate](LargeGaps/PhaseEstimate.lean), [ProbeError](LargeGaps/ProbeError.lean), [PrimeUnconditional](LargeGaps/PrimeUnconditional.lean) |

The proof uses the appendix for the single-prime estimate. It restricts the support parameter to at most $1/1000$ and takes $w>12h$. The broader Bombieri–Vinogradov argument in Section 3 is an alternative in the paper. Several intermediate theorems describe implications under distribution hypotheses. The final proof constructs `analytic_input` directly from `prime_unconditional`, `rough_loss` and `joint_input`. It requires no distribution hypothesis.

## Reproduce the proof

Use Lean 4.36.0 with the pinned Mathlib revision in [lakefile.toml](lakefile.toml). From this directory, with Elan, Git, Bash and Python 3.9 or later installed, run

```sh
lake exe cache get
bash verify.sh 4
```

The argument sets the maximum number of simultaneous Lean processes. Use 1 on a memory-constrained system. The script keeps Mathlib and its dependencies on the search path, excludes the usual project build directory and creates a new empty output directory. It invokes Lean on each source file in dependency order. It then runs [audit.lean](audit.lean) in a separate Lean process, checks the statements and axiom lists with [check.py](check.py), and runs [Statements.lean](Statements.lean) separately. The replay retains its own compiler logs in the new directory. The archived run used an existing local Mathlib cache with the same toolchain and dependency lock.

For a standard incremental build use `lake build LargeGaps.Conclusion` and `lake env lean Statements.lean`. The PDF build is described in [paper/README.md](paper/README.md).

## Verification records

- [Clean build and axiom output](verification/rebuild.log) covers 344 project modules and 799 distinct declarations.
- [Independent statement import](verification/statements.log) reports the dependencies of both final theorems. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [Statement and source checks](verification/check.log) and [file hashes](SHA256SUMS) are included. Run `shasum -a 256 -c SHA256SUMS` here to verify the archived files.

OpenAI models assisted substantially with the mathematics, formalization and exposition. [Base](LargeGaps/Base.lean) adapts arithmetic lemmas from DCYYSOFT's earlier public [R78 development](../R78/). No other project directory is needed to compile this proof.

The build completed with nonfatal Lean linter and deprecation warnings. The summary log lists successful module builds and the independent import output. Per-module diagnostics are retained locally by the replay script.
