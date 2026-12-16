# A finite Lean proof for Erdős problem 287

**DCYYSOFT · R78 · row 2248**

Let \(k\ge2\) and let \(s:\mathrm{Fin}\,k\to\mathbb N\) be strictly increasing. Suppose \(s_0>1\) and \(\sum_i 1/s_i=1\) in the reals. If the last denominator satisfies
\[
 s_{k-1}\le U=\left\lfloor 2\cdot5481495030379787^{127}\exp(1)\right\rfloor ,
\]
then some consecutive difference is at least three. The endpoint is inclusive. Its [full decimal expansion](endpoint.txt) has 2,000 digits and begins with 37627088526740878. Lean proves \(10^{1999}\le U<10^{2000}\). The unrestricted problem and all larger maxima remain outside the theorem.

The main source is [Erdos287/R78.lean](Erdos287/R78.lean). Compare the [unrestricted statement](statement.txt) with the literal statement at the end of that file. The single added hypothesis is the bound on the last denominator. The definition of the maximum gap, the first-term constraint, strict order and the exact real reciprocal sum are unchanged.

| Name under `Erdos287.R78` | Meaning |
|---|---|
| `B2209.finite` | Linked theorem after rows 2209 through 2248 |
| `increment` | Independent interval above the exact R77 floor through \(U\) |
| `finite_R78` | Inclusive theorem by splitting at R77 and using that increment |
| `frozen_statement`, `linked_statement` | The two proofs at the literal bounded type |
| `endpoint_decimal`, `digits`, `strict_extension` | Exact value, scale and strict increase over R77 |

## Reproduce the proof

Use Python 3.9 or later, Git and a Lean installation managed by elan on Linux or macOS. The [toolchain](lean-toolchain) selects Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. [Lake](lakefile.toml) and the [lockfile](lake-manifest.json) pin Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and include the dependency revisions. Start in this directory. Use an unused sibling path for the output.

```sh
python3 -B check.py --files-only
lean --version
lake exe cache get
python3 -Bu check.py --out ../r78-replay
```

The cache step obtains the upstream dependencies and may require substantial network transfer and disk space. Skip it if the locked dependencies and their compiled files are already present. Preserve the supplied lockfile. The default replay takes its dependency path from Lake and checks the Mathlib checkout revision. It removes this project's Lake build path. It rejects any dependency path containing Erdos287 objects.

An offline replay may instead use an existing dependency-only cache with the same toolchain and exact revisions. Put the matching Lean executable on PATH. Set `ERDOS287_MATHLIB_PATH` to the colon-separated directories containing the upstream Lean modules, including Mathlib and its dependencies. Then run the same Python command with a new output path. This mode skips Lake and needs a separately authenticated dependency cache. The release contains no prebuilt project objects.

The script creates an empty project library, compiles all 98 modules serially with `lean -j1 -s 131072`, then runs [audit.lean](audit.lean) in a fresh Lean process. It checks the inventory and hashes, compares the literal type, rejects diagnostics and verifies the printed axiom lists. The Lean audit itself uses guarded messages. The expected axioms are exactly `propext`, `Classical.choice` and `Quot.sound` for each audited theorem. Read `logs/audit.log` in the output directory. A successful run produces `result.json` and ends with a PASS line. The JSON includes source, log and compiled-object hashes. Object hashes can vary across environments.

Allow tens of minutes for a full replay, depending on processor and storage speed. The serial run uses one Lean process at a time. Allow about 4 GiB of available memory for that process and 1 GiB of working space in addition to the toolchain and upstream caches. No search or external prime database is needed. The included Python script orchestrates the compiler. All mathematical dependencies, primality proofs, interval joins and floors are checked by Lean.

## How the proof fits together

1. [R9](Erdos287/FiniteR9.lean) handles the small range and a table of 2,430 pairs. The two files in [certificates](certificates) are read by Lean at elaboration time. Their resulting terms and proofs are checked by the kernel.
2. [R72](Erdos287/Extension.lean) proves a one-row increment and its stronger inclusive corollary `finite_extra_row`. [R77](Erdos287/R77.lean) adds 176 rows and reaches \(\lfloor 2\cdot455308901^{127}\exp(1)\rfloor\).
3. R78 adds 2,072 rows in 33 blocks. The number after `R78Block` and `R78Link` is the first row of the block. Each block contains the actual pairs and prime certificates. Each link checks its placement, extends the preceding range and verifies an exact floor. The [last link](Erdos287/R78Link2209.lean) ends at row 2248. The [separate interval proof](Erdos287/R78Interval.lean) starts above the R77 bound.
4. For the extension rows put \(t=2q^{127}\). A gap of at most two would force the sequence to meet the adjacent pair \(t,t+1\) whenever the pair is inside its span. Prime-power divisibility excludes both positions through \(\lfloor et\rfloor\). A sequence starting later has insufficient reciprocal mass. [The row lemma](Erdos287/ExtensionRow.lean) gives this argument. [The core](Erdos287/R78Core.lean) separates rational joins from the exact real floor. Lower and upper rational Taylor bounds must give the same integer floor.

The data are sufficient to replay the proofs without the discovery programs mentioned in historical source comments. See [provenance and AI disclosure](PROVENANCE.md) for the origins of the witnesses and scope of attribution. The package makes no priority claim.
