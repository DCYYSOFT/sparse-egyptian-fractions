-- Adapted from DCYYSOFT, Erdos287/R78, Layers and Harmonic.
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace LargeGaps
open Finset

/-- The low denominators have a common multiple still missing the chosen
prime power. This also applies when the low set is empty (lcm = 1). -/
theorem low_common {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (L : Finset ℕ)
    (hpos : ∀ i ∈ L, i ≠ 0) (hl : ∀ i ∈ L, ¬ p^r ∣ i) :
    ¬ p^r ∣ L.lcm id := by
  have nz : L.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hpos
  rw [hp.pow_dvd_iff_le_factorization nz, Finset.factorization_lcm (f := id) hpos p, not_le]
  exact lt_of_le_of_lt (Finset.sup_le (a := r-1) (fun i hi => by
    have := hl i hi
    rw [hp.pow_dvd_iff_le_factorization (hpos i hi)] at this
    change i.factorization p ≤ r-1
    omega)) (by omega)

/-- Clearing the low part of a unit sum forces p to divide the scaled
high part W. The scale C may be any integer for which W is integral. -/
theorem layer_divides {p r C W : ℕ} (hp : p.Prime) (hr : 0 < r)
    (A : Finset ℕ) (ha : ∀ i ∈ A, i ≠ 0)
    (unit : ∑ i ∈ A, (1 : ℝ)/i = 1)
    (hw : ((p^r*C : ℕ) : ℝ) * (∑ i ∈ A.filter (p^r ∣ ·), (1 : ℝ)/i) = W) :
    p ∣ W := by
  let L := A.filter (fun i => ¬p^r ∣ i)
  let D := L.lcm id
  let K := ∑ i ∈ L, D/i
  have hn : ∀ i ∈ L, i ≠ 0 := fun i hi => ha i (mem_filter.mp hi).1
  have hd := low_common hp hr L hn (fun _ hi => (mem_filter.mp hi).2)
  have hk : (K : ℝ) = D * ∑ i ∈ L, (1 : ℝ)/i := by
    simp only [K, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_div (show i ∣ D from Finset.dvd_lcm hi) (by exact_mod_cast hn i hi)]
    ring
  have split : (∑ i ∈ A.filter (p^r ∣ ·), (1 : ℝ)/i) + (∑ i ∈ L, (1 : ℝ)/i) = 1 :=
    (sum_filter_add_sum_filter_not ..).trans unit
  have eq : W*D + (p^r*C)*K = (p^r*C)*D := by
    apply Nat.cast_injective (R := ℝ)
    push_cast only [Nat.cast_add,Nat.cast_mul]
    rw [← hw, hk, Nat.cast_mul]
    linear_combination ((p^r : ℕ) : ℝ) * C * D * split
  by_contra hv
  have cop := (hp.coprime_iff_not_dvd.mpr hv).pow_left r
  apply hd
  apply cop.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (show p^r ∣ p^r*C*K by simp [mul_assoc])).mpr
  rw [eq]
  simp [mul_assoc]

end LargeGaps

namespace LargeGaps
open Finset

private theorem real_harmonic (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (1 : ℝ)/i := by
  have h : harmonic n = ∑ i ∈ Icc 1 n, (i : ℚ)⁻¹ := by
    rw [harmonic, range_eq_Ico, sum_Ico_add' (fun i : ℕ => (i : ℚ)⁻¹) 0 n (c := 1)]
    simp only [Ico_add_one_right_eq_Icc]
  rw [h]
  simp [one_div]

/-- Strict log comparison at the right endpoint includes the floor even
when no rational slack is supplied by the interval certificate. -/
theorem touches_left (A : Finset ℕ) {t M : ℕ} (ht : 0 < t) (hM : t < M)
    (hlim : (M : ℝ) ≤ t * Real.exp 1) (ub : ∀ i ∈ A, i ≤ M)
    (unit : ∑ i ∈ A, (1 : ℝ)/i = 1) : ∃ i ∈ A, i ≤ t := by
  by_contra! hn
  have dis : Disjoint (Icc 1 t) A :=
    disjoint_left.mpr (fun i hi ha => (hn i ha).not_ge (mem_Icc.mp hi).2)
  have sub : Icc 1 t ∪ A ⊆ Icc 1 M := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · have := mem_Icc.mp hi; exact mem_Icc.mpr ⟨this.1, by omega⟩
    · exact mem_Icc.mpr ⟨by have := hn i hi; omega, ub i hi⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (1 : ℝ)/i)
    sub (fun _ _ _ => by positivity)
  rw [sum_union dis, unit, ← real_harmonic, ← real_harmonic] at bound
  have strict := Real.strictAnti_eulerMascheroniSeq' hM
  simp only [Real.eulerMascheroniSeq', ite_eq_right ht.ne', ite_eq_right (ht.trans hM).ne'] at strict
  have logle := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast ht.trans hM) hlim
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at logle
  linarith

end LargeGaps
