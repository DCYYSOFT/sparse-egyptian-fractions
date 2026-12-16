# R78 verification record

DCYYSOFT · 16 December 2026 · AI-assisted internal review

The independent project rebuild started with an empty output directory and used only the distributed project sources and the pinned upstream dependencies. Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) compiled 98 modules. Separate processes checked the literal bounded statement and the [axiom audit](../audit.lean). See the [13 recorded axiom lists](axioms.txt). The two proofs share the same row certificates.

This run used cached upstream objects. The local Mathlib source files were compared with the source archive for revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The upstream compiler and library objects were trusted. The project build used independent processes for available modules with the same Lean flags as the [serial reproduction guide](../README.md).

A separate integer calculation checked 4,678 consecutive joins and all 33 R78 block endpoints. For each threshold $t=2q^r$, the lower and upper products using the degree-900 exponential sum and the error bound $1/(900\cdot900!)$ gave identical floors. The last one matched [all 2,000 digits](../endpoint.txt).

The source manifest before adding this verification directory had SHA-256 `a822762f52cfa240c0d5030968029b4772fe44dfcbbac8a828b95cfa9f524ac4`. The distributed manifest also covers the verification files. The conclusion includes the stated upper endpoint. The unrestricted conjecture remains open in this work.
