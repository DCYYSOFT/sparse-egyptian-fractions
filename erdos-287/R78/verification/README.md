# R78 verification record

DCYYSOFT · 16 December 2026 · AI-assisted internal review

## Runner correction on 16 December 2026

The [first release](https://github.com/DCYYSOFT/sparse-egyptian-fractions/commit/b71f0dd08da4ddc84282f0b3f721179eb45b213f) used `Audit.log` and `audit.log`. On case-insensitive filesystems the serial runner stopped before the final import because the second file already existed. The independent build used separate log locations and missed this packaging defect. Users of that release should update to this revision and choose a fresh output directory.

Version 2 names the earlier log `R9Audit.log`. The corrected [runner](../check.py) completed all 99 invocations from an empty output directory. All 99 log names are distinct even after case folding. The final `audit.log` matched the independent audit byte for byte. All Lean files, certificates, dependency pins and the numerical endpoint are unchanged.

## Independent proof checks

The independent project rebuild started with an empty output directory and used only the distributed project sources and the pinned upstream dependencies. Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) compiled 98 modules. Separate processes checked the literal bounded statement and the [axiom audit](../audit.lean). See the [13 recorded axiom lists](axioms.txt). The two proofs share the same row certificates.

This run used cached upstream objects. The local Mathlib source files were compared with the source archive for revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The upstream compiler and library objects were trusted. The project build used independent processes for available modules with the same Lean flags as the [serial reproduction guide](../README.md).

A separate integer calculation checked 4,678 consecutive joins and all 33 R78 block endpoints. For each threshold $t=2q^r$, the lower and upper products using the degree-900 exponential sum and the error bound $1/(900\cdot900!)$ gave identical floors. The last one matched [all 2,000 digits](../endpoint.txt).

The [v2 source manifest](../SHA256SUMS) has SHA-256 `75e464dde2e3cbde9ec2ee05a25375a7d387d0c5878f09112e49969f4fc936fd`. The [repository manifest](../../../SHA256SUMS) covers the source manifest and the two verification files. The conclusion includes the stated upper endpoint. The unrestricted conjecture remains open in this work.
