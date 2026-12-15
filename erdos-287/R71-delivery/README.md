# A quantitative tail bound for denominator gaps in Egyptian fractions

**R69–R71 working manuscript and checked finite core** · 15 December 2026

Start with the [paper](manuscript/paper.pdf), [proof dependencies](DEPENDENCIES.md) and [map of formal statements](FORMAL-SCOPE.md). The [LaTeX entry point](manuscript/paper.tex) includes the section sources and bibliography. Authorship is left open. The text records AI assistance and the roles of Peng's work and the classical analytic inputs.

## Scope of the result

For a strictly increasing list of at least two integer denominators starting at 2 or higher and with reciprocal sum one, write M for its largest element. The manuscript gives a paper argument for a gap of at least three when

\[
 M\ \ge\ M_* = 2^{\,2^{4096P}},\qquad
 P=10^6 k^3\kappa^2,\qquad k=26\cdot2^{3350000},\qquad
 \kappa=3350005.
\]

The third iterated binary logarithm of this specific cutoff is strictly between **10050089.384351** and **10050089.384352**. This arithmetic statement is machine checked. The large-M theorem is a working analytic proof that still needs expert review. The manuscript does not solve Erdős problem 287. Even alongside the earlier separate finite result up to \(B_9=\lfloor 2e\,116946569^{127}\rfloor\), the interval \(B_9<M<M_*\) remains untreated by this combination. That earlier development is outside this build.

The finite development proves the following.

- A sharp disjunction at 2/7 for arbitrary normalized finite weights, including the obstruction below the threshold.
- Existence of the divisible-difference template for 2 through 145 groups under the bit and divisibility hypotheses. The omitted number, either 1 or any prime above 4k, can be specified first. The proof supplies the sieve estimate, point selection, translation, heights and lcm bounds.
- Universal bounds and attaining rational points for 67 original comparisons and 27 further power or geometry comparisons over real parameter domains. D20 is a deliberately positive loss for an extra hypothetical factor. It is excluded from the live estimates.
- The implication from single and within-group pair moment bounds to separated hits for a finite weighted sample. The moments for the actual prime indicators are proved on paper.
- Real endpoint and modulus inequalities, a parameter family for all integer exponents at least 3350000, a concrete instantiation at 3350000 and the strict decimal interval above.

For entry points see [Grouping](lean/Grouping.lean), [Template](lean/Template.lean), [Extrema](lean/Extrema.lean), [Moments](lean/Moments.lean), [Instances](lean/Instances.lean) and [DecimalCut](lean/DecimalCut.lean). The conductor analysis, spectral estimates, signed dispersion, sieve, construction of the prime moments and deduction of a gap from the prime hits remain on paper. The three earlier AI-assisted reviews cover preceding arguments within the limits described in the ledger. They do not certify this consolidated manuscript or the delivery source.

## Reproduction

Run the commands from this directory. The checker verifies [SHA256SUMS](SHA256SUMS) first, uses a temporary subdirectory under `work/` and leaves the delivered files unchanged. The manifest records content integrity. It carries no digital signature. The source archive excludes toolchains, third-party sources, caches and compiled objects.

### Exact arithmetic and regeneration

Use Python 3.10 or later with assertions enabled. The basic replay uses only the standard library.

```sh
python3 -B verify.py
```

[generate.py](certificates/generate.py) regenerates the [exact table](certificates/extrema.csv) and Lean extrema. [build.py](certificates/build.py) regenerates the [axiom inventory](lean/Audit.lean). All three outputs are checked byte for byte. The separate [check.py](certificates/check.py) recomputes the arithmetic directly from the lengths and parameters, compares to the table and replays [arithmetic.log](logs/arithmetic.log). Its 9160 small CRT tests and weighted-pair examples are regression checks. The CRT tests do not formalize the analytic phase calculation. The real inequalities in the table are proved universally in Lean. The Python log interval uses a different series from the Lean proof.

### Lean rebuild

Use the actual Lean binary from Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and a prepared Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with its matching precompiled imports and dependencies in the standard `.lake` directories. See the [dependency revisions](lean/pins.json), [toolchain](lean/lean-toolchain) and [Mathlib source digest](lean/source-tree.txt). The checked local archive of this Mathlib revision had SHA-256 `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f`. Its 8713 Mathlib source files, including the root import file, were compared with the local tree. The verifier recomputes the tree digest and checks the toolchain and dependency manifest. It trusts the installed compiler and prepared libraries. It performs no network access or Lake update.

```sh
LEAN=/tmp/e287tool/bin/lean MATHLIB=/tmp/e287math python3 -B verify.py --lean
```

These local paths are defaults. On another host set `LEAN` to the path under the actual toolchain's `bin/` directory and `MATHLIB` to the checkout root. The driver compiles all 17 modules in a fresh directory with its own search path. A source scan, compiler diagnostics and the complete [axiom report](logs/axioms.log) are checked. [build.log](logs/build.log) records the individual hashes, 191 audited entries, 150 public theorems and the union of the axiom lists. The only axioms recorded are `propext`, `Classical.choice` and `Quot.sound`. There are no local axioms, placeholders or `native_decide` proofs.

### PDF and source checks

[typeset.log](logs/typeset.log) and [paper.log](manuscript/paper.log) record the LaTeX build. [pdfcheck.log](logs/pdfcheck.log) records the distributed PDF hash, page count, rendering bounds, text and key labels. The optional checks used Python 3.12.16, pypdfium2 5.13.0, Pillow 13.0.0 and Tectonic 0.17.0 with a populated TeX bundle cache. `--pdf` needs only the two Python packages in addition to the basic interpreter. `--tex` additionally requires Tectonic and its bundle. For a fully offline replay, use a populated Tectonic cache. The executable can be set with `TECTONIC` and the cache with `TECTONIC_CACHE_DIR`.

```sh
python3 -B verify.py --pdf
python3 -B verify.py --lean --pdf --tex
```

The last command also rebuilds a separate PDF, checks the typesetting log and renders every page of both copies. Byte equality of recompiled PDFs is not required because metadata can change. The delivered PDF itself is covered by the manifest.

**Status.** Local R71 delivery complete. No publication, submission or claim. Research paused before R72.
