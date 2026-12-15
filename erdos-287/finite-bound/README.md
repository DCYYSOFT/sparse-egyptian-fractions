# A Lean-verified finite bound for Erdős problem 287

**DCYYSOFT · 15 December 2026 · R72**

For every strictly increasing sequence of at least two integer denominators greater than one with reciprocal sum exactly one, some consecutive gap is at least three provided the largest denominator satisfies

$$M \le \lfloor 2e\cdot117348821^{127}\rfloor \approx 3.6234582814\times10^{1025}.$$

Read [the strongest theorem, finite_extra_row](Erdos287/Extension.lean), the [statement audit](Erdos287/ExtensionAudit.lean) and the [reimport log](logs/reimport.log). This verifies a finite prefix of [Erdős problem 287](https://www.erdosproblems.com/287). The unrestricted problem remains open in this work.

## Provenance and scope

The R9 table contains 2,430 rows. The last 37 base–exponent pairs come from [Chen's effective preprint](https://doi.org/10.5281/zenodo.25079898) and are checked again here. The new row raises that endpoint by approximately 54.66%. No claim of priority is made. OpenAI models assisted with mathematical reasoning, certificate search, Lean implementation, checking and documentation. The finite proof does not depend on the separate large-scale manuscript in this repository.

## Exact bounds

The target theorem is [Erdos287.R72.finite_R72](Erdos287/Extension.lean). It uses the literal Fin-indexed assumptions and the maximum gap from the original R9 development. It asserts a gap of at least 3 for any admissible sequence of reciprocal sum 1 whose last denominator M is at most U. The extra row also yields the stronger theorem Erdos287.R72.finite_extra_row with bound V.

| Symbol | Exact natural number | Approximate value |
|---|---|---|
| T | 2 · 116946569^127 | 8.62 · 10^1024 |
| B | ⌊T exp(1)⌋ | 2.342799175263219 · 10^1025 |
| U | ⌊T exp(40157/40000)⌋ | 2.352012731802455 · 10^1025 |
| W | 2 · 117348821^127 | 1.33 · 10^1025 |
| V | ⌊W exp(1)⌋ | 3.623458281408631 · 10^1025 |

The interval (B,U] is proved by Erdos287.R72.increment, and (B,V] by Erdos287.R72.row_increment. Both inclusive theorems split at exactly B and call the **original** [Erdos287.R9.finite_R9](Erdos287/FiniteR9.lean) below and including B. [ExtensionAudit](Erdos287/ExtensionAudit.lean) repeats the literal local maximum-gap formula, checks the first integer B+1, the relative gains and exact decimal V, and guards the axiom lists. U is checked as a decimal in [ExtensionEndpoint](Erdos287/ExtensionEndpoint.lean). See [the exact values](logs/exact-lean.log) for the integers B, U, V, U−B and V−B.

## Why one row suffices

The formal proof of the fixed endpoint takes a shorter arithmetic route. It has no hypotheses about the paper's factorial comparison, omitted mass estimates, or any future supply of prime pairs. It does not formalize the general weighted bound for arbitrary scales.

For a single additional witness, the intended window was 3T/2≤W≤2T. With the exponent fixed at 127 this leaves a small interval of possible bases. A polynomial congruence sieve on [117330000,117580000) removed the forbidden classes of q and 2q^127+1. In particular for odd primes l with gcd(127,l−1)=1, the latter class is ((l−1)/2)^(127^(-1) mod (l−1)) mod l. The sieve used primes up to 2^20, trial-divisor classes for q only through the square root, and ordered the 739 surviving bases by the size of the recursive factorization of q−1, then by q. The selected pair is (117348821,127). Reproduction of the theorem needs just this pair and its fixed Lucas tree. The selection process is outside the trusted proof.

[ExtensionRow](Erdos287/ExtensionRow.lean) checks the base prime from the complete factorization q−1=2²·5·179·32779, recursively down to 2. For P=W+1 the factorization P−1=2q^127 and Lucas witness P−4 are checked by R9's kernel-reduced modular powers. The natural number placements are also kernel computations. No new entry is inserted into the old table.

For B<M≤V we have W<M and M≤W exp(1)<3W. R9's harmonic inequality forces a selected denominator at or below W. All gaps ≤2 would force selection of W or W+1. The powers q^127 and P forbid these two positions by the exact denominators lemma of [Five](Erdos287/Five.lean), giving the contradiction. The new row is certified throughout its full interval. The intermediate endpoint U is strictly inside that interval.

The requested real exponential is handled without rounding assumptions. For x=40157/80000, the sum through degree n has denominator n!·80000^n. A recurrence computes the numerator. At n=480 the sum and the sum plus twice the next term bound exp(x). After squaring and multiplying by T the two rational floors agree in the kernel. For V the original degree-600 exponential bracket is applied to W. In particular the two actual mathematical floors are derived before comparing their integer forms.

## Clean reproduction

The sources here are standalone. The original 16 Lean sources, two input tables, toolchain, lakefile and manifest are byte-identical to their recorded R9 hashes in [R9-SHA256SUMS](R9-SHA256SUMS). The four added modules are ExtensionRow, ExtensionEndpoint, Extension and ExtensionAudit. No Lean or project object file is an input from this directory.

The pinned toolchain is Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, with Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The check imports a prebuilt dependency set at that revision and builds the project into a new empty directory, printed at startup. It does not update any dependency. Use a POSIX shell, shasum, and optionally Python 3.9 or later for secondary checks.

From this directory, use a Lean 4.36.0 installation and an existing Mathlib checkout at the pinned revision with compiled dependencies. Replace the example path below. Obtain the search path from the dependency checkout so it cannot import stale project objects.

    export MATHLIB_ROOT=/absolute/path/to/mathlib4
    export ERDOS287_MATHLIB_PATH="$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)"
    shasum -a 256 -c SHA256SUMS
    ./check.sh
    python3 -B verify.py

The checker prints progress by module. The 203 original Lucas batches in Primes can take most of the run. The final audit guards exactly propext, Classical.choice and Quot.sound. Supplementary replay with verify.py checks the fixed new base by trial division and verifies the large prime by the order of 4. It computes the floors using a different direct Taylor estimate through degree 550. It is independent of the proof terms. Neither Python script supplies facts to Lean.

The main records are [clean build and theorem statements](logs/clean.log), [toolchain context](logs/toolchain.log) and [independent arithmetic replay](logs/exact-lean.log).

## Reload the finished proof

After check.sh finishes, substitute the new absolute directory printed after “New empty output directory” for BUILD in the command below.

    ./inspect.sh BUILD

The [separate import](logs/reimport.log) printed the statements, proof branches and axiom dependencies from the newly created files. [Fresh object hashes](logs/fresh-objects.sha256) identify the exact local output of that run. Byte equality of object files across machines is not a mathematical prerequisite. [The original comparison](logs/original-comparison.log) records the bytewise and digest checks against the pre-existing R9 directory.

Temporary directory prefixes in the archived logs have been replaced with placeholders.
