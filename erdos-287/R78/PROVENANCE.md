# Provenance and AI disclosure

DCYYSOFT prepared this finite-range proof and release package for [Erdős problem 287](https://www.erdosproblems.com/287). OpenAI models assisted substantially with mathematical reasoning, witness discovery, certificate generation, Lean implementation, testing and documentation. The files provide a reproducible finite result. No claim of independent peer review or proof of the unrestricted problem is made here.

## Input witnesses and earlier work

The first two entries of [the R9 table](certificates/all-pairs.txt) are (53, 1) and (131, 1). Entries 3 through 2393 were found during the project's earlier computations. The final 37 entries, 2394 through 2430, are credited to Wankang Chen, [An Effective Theorem for Erdős Problem 287](https://doi.org/10.5281/zenodo.25079898), version 2.3.0, Section 10 ([source snapshot](https://github.com/Usernames686/erdos-287-asymptotic-preprint/tree/46a0a033aaa06c6cfdde90d54b02e5c3a2d116e2/effective_main)). The table includes its own [primality witnesses](certificates/prime-witnesses.txt). The proof checks the full R9 chain locally and assumes no analytic theorem from that work.

For earlier formal work see Reza Ramji's [Main28.lean](https://github.com/Zed-Rez/erdos-287-lean/blob/2b2ecb1022cc3bfe249d9733003d3488f2d3027f/P287/Main28.lean) and the [problem discussion](https://www.erdosproblems.com/forum/thread/287). This project does not import that proof.

R72, R77 and R78 use the project's additional witnesses. The R78 numbering continues the 176 R77 extension rows. R9 table indices are separate. R78 ends at its last fully linked block, rows 2209 through 2248. The published input for each extension consists of the Lean terms in this source tree. Earlier discovery transcripts and generators are unnecessary for verification. No theorem relies on finding a next row, search completeness, a heuristic about prime density, or a claim that the chain is shortest.

Lean and Mathlib are upstream dependencies under their respective licenses. Their exact revisions are stated in [the build instructions](README.md).
