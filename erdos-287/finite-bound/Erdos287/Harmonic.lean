import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Erdos287.R9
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

end Erdos287.R9
