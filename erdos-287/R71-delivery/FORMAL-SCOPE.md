# What the Lean development verifies

All names below have prefix `E287.`. The proof source is in [lean](lean/). The checked target is a **finite and real-arithmetic core** of a paper argument. No analytic result about the distribution of primes is postulated in Lean. In particular there is no Lean declaration asserting the gap theorem for all sufficiently large maxima or for all maxima.

## 1. Map from the paper to statements

| Paper | Public declarations | Exact coverage |
|---|---|---|
| §2.1 | [Grouping](lean/Grouping.lean) `sharp_grouping`, `grouping_sharp`, [Numerics](lean/Numerics.lean) `split_exponents` | Every finite family of nonnegative reals of sum one, every real σ in [2/7,1/3). Either one entry is at least σ or a subfamily has sum in [1−3σ,1/4]. Seven equal weights witness failure for every σ in [1/4,2/7). The concrete affine choice of σ is covered over the full revised θ,ξ domain. |
| §2.2 | [Avoid](lean/Avoid.lean) `progression_count`, `finite_sieve`, `avoid_many` | Discrepancy at arbitrary integral depth for a progression with any specified forbidden residue sets at distinct primes above 2k. The existence corollary uses at most k⁴ primes and length at least the progression modulus times 2^(1000 k a²). |
| §2.3 | [Residues](lean/Residues.lean), [Edges](lean/Edges.lean), [Selection](lean/Selection.lean), [Translation](lean/Translation.lean), [Template](lean/Template.lean) `params_of_bits`, `short_template` | A complete existence proof, including choice of the actual points and translation, for every 2 ≤ G ≤ 145 with k = G·width, width positive, and the displayed bit hypotheses. The omitted number is 1 or **any** prime >4k. It can be chosen first. The construction uses no hypothesis about the availability of a tuple or a sieve main term. |
| §2.4 | [Scale](lean/Scale.lean) `tower_margin`, `modulus_budget`, `dispersion_budget` and [Endpoint](lean/Endpoint.lean) `endpoint_scale` | For every integer M ≥ tower(P), with P≥100, real endpoints throughout [6.997,6.999], working bounds 1≤S≤D≤2^(P²), 1≤A≤D, 1≤W≤D·U^U, U=2^(2P), and 1≤k≤P, prove the two logarithmic intervals and both inequalities (D0). The bound for log L and the extension to every real scale above the floor are separate theorems. |
| §§2.3–2.4, 11 | [Instances](lean/Instances.lean) `template_to_scale`, `template_endpoint`, `core_family`, `chosen` | Transfer from the actual lcm and spacing to the endpoint inequalities. For every integer n≥3350000 the k=26·2^n family meets the bit, construction, rectangle and lower tower requirements. `chosen` specializes the entire proposition `core` at n=3350000. Quantification over the omitted prime is outside the existential for the tuple. |
| §§5, 9–13 | [Numerics](lean/Numerics.lean) `joint_loss`, `row_checks`, `endpoint_checks`, `log_forms`, `tensor_checks` | Algebraic elimination at the two simultaneous high corners for arbitrary real δ,b,τ,σ. Includes the full 1358τ. Exact fixed-row slack, support, spectral switch, sieve and final multiplier arithmetic, endpoint constants including the strict inequality involving exp(1), dimension logarithm, Chebyshev coefficient and T>1204.50. |
| §9 and appendix | [Extrema](lean/Extrema.lean) `Extrema.A01`–`A28`, `B01`–`B28`, `C01`–`C11`, `D01`–`D27` | For each expression, a universal upper bound on the **continuous real domain**, a concrete rational point of equality and the strict sign. For the twelve completed losses the bound includes the 10⁻¹⁵ allowance and strict comparison with −τ/4. D10 covers both cutoffs. D20 is a positive stress test. |
| §13 | [Occupancy](lean/Occupancy.lean) `seven_bound`, `occupancy_constant`, `eight_groups`, `group_pair` and [Moments](lean/Moments.lean) `sum_singles`, `sum_pairs`, `separated_hits` | Arbitrary finite sample, nonnegative real weights, positive total mass, 26 groups of arbitrary equal positive width and idempotent real indicators. Given the individual normalized single and same-group pair bounds and the mass upper bound, derive two actual indicators equal to one in the same sample with group separation 7 through 19. Neither the second-moment conclusion nor separation is an assumption. |
| Abstract and §13 | [DecimalCut](lean/DecimalCut.lean) `tower_lg3`, `scaled_lg3`, `decimal_fraction`, `decimal_cut` | For the literal natural tower in the paper, the third iterated real binary logarithm lies strictly between 10050089.384351 and 10050089.384352. The proof reduces the exponent symbolically, then bounds a real log series. The independent rational certificate uses an atanh series. |

## 2. Exact interfaces

`ShortTemplate k a width o f S` uses zero-based indices 0 through k−1. The upper height is strict at exponent 100000 k³a² and the lcm bound is strict at k times that exponent. The spacing condition is one-sided, with error less than 10⁻⁴ S. Each positive difference divides both endpoints. Coprimality with o is proved on the individual vertices and on their lcm. The only significance of f outside the specified range is to give it a conventional total function type.

The scale variable P in `scale` equals 10⁶ k³a². The hypotheses about A,W in `template_endpoint` are elementary size premises. In the paper A=D/aⱼ and W is the product of the indicated eligible primes. A≤D follows by division. The factor of W supported on primes of D divides D. Its remaining factor uses at most U primes each at most U. This supplies the upper bound W≤D·U^U. The extra lower bound W≥D used for the slope argument follows on paper by Bertrand's postulate. The proof does not replace W by W₊ in (D0).

The moment interface takes U=ℋ₊ I, T as in §11, m=k/26 and the sample to be the integers of the common interval. With u=10⁻⁵, η=10⁻⁷ and bₛ=.541698 the hypotheses in `separated_hits` are

- 0 < total weight ≤ (1+u)U, U>0, T≥1204.
- Each single weight sum is ≥ (1−u)(1−η)TU/(26m).
- Each ordered distinct pair in a common group has weight sum ≤ (2/bₛ+.0003+u)(1+η)T²U/(26m)².

On paper these follow from (O1), (O2) and the rectangle integrals. The Lean proof of this implication's **consequence** can be applied to any sample meeting those inputs. It does not establish those inputs for the prime indicators. The proof bounds the number of ordered off-diagonal terms by 26m² after removing the diagonal exactly.

## 3. Arithmetic table conventions

The [CSV](certificates/extrema.csv) records an exact expression, domain, maximum, four-bit endpoint choice and witness. In that order the variables q,x,z,r are θ,ξ,m or ν,ρ. In Type I z=m. In Type II z=ν. The two capacities impose ξ−s₀≤ρ≤b−s₀. The endpoint selector uses 0 for lower and 1 for upper. When two branches tie either witness is sufficient. The theorem proofs use linear arithmetic on the entire region and do not rely on correctness of the generating Python program. In particular the CSV is a redundant human-readable index.

D01–D05, D10–D15 and D21–D23 are length, phase or capacity checks. D06–D09, D16–D19 and D24–D27 are diagonal, completed zero, regular and exceptional losses. D20 adds θ/2 to the natural Type II diagonal and attains +.0003920001. The paper shows why this extra loss is absent. The certificate proves the extrema of the expressions, leaving the analytic derivation of the expressions to the manuscript.

## 4. Trust boundary and exclusions

The source audit enumerates all explicitly exported theorems, definitions, structures, their constructors and projections. The [axiom log](logs/axioms.log) contains 191 entries, including all 150 public theorems. Private declarations are checked during compilation and their axiom dependencies are followed transitively. The audit does not purport to enumerate compiler-generated recursors or every generated equation lemma. The union is `propext`, `Classical.choice`, `Quot.sound`. See [build.py](certificates/build.py) for the exact source scan and the requirement that every audited name be present.

The logical proof objects rely on Lean's kernel, the pinned imports and their normal trust base. No local axiom, proof placeholder, native reduction oracle or unproved analytic black box was added. Python checks, manuscript calculations and large-input asymptotics do not enter the kernel. The spectral formulas, character estimates, sieve, construction of the analytic moments and the final arithmetic deduction from prime hits are paper arguments. There is no claim of a formal verification of Theorem 1. The pre-existing finite-range result was not recompiled as part of this delivery.
