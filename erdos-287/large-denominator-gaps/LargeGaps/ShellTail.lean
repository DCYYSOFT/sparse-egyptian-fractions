import LargeGaps.Shell
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap
noncomputable section

theorem shell_cover (X : ℕ) : X ≤ shellTop X := by
  rw [shell_power,← pow_mul]
  exact (Nat.lt_two_pow_self (n := X)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem shell_tail (f : PrimitiveChar → ℝ) (P : PrimitiveChar → Prop) {Z : ℝ} (zp : 0 ≤ Z)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ I : Finset PrimitiveChar,
      (∀ x ∈ I, shellTop j < x.q ∧ x.q ≤ shellTop (j+1) ∧ P x) →
      (∑ x ∈ I, f x) ≤ Z*(1/2)^j)
    (j : ℕ) (jp : 1 ≤ j) (I : Finset PrimitiveChar)
    (hi : ∀ x ∈ I, shellTop j < x.q ∧ P x) :
    (∑ x ∈ I, f x) ≤ 2*Z*(1/2)^j := by
  classical
  have u (k : ℕ) (le : j ≤ k) (J : Finset PrimitiveChar)
      (b : ∀ x ∈ J, shellTop j < x.q ∧ x.q ≤ shellTop k ∧ P x) :
      (∑ x ∈ J, f x) ≤ 2*Z*((1/2)^j-(1/2)^k) := by
    induction k,le using Nat.le_induction generalizing J with
    | base =>
      have e : J = ∅ := eq_empty_iff_forall_notMem.mpr fun x m =>
        (not_lt.mpr (b x m).2.1) (b x m).1
      simp [e]
    | succ k le ih =>
      rw [← sum_filter_add_sum_filter_not J (fun x => x.q ≤ shellTop k)]
      have v := ih _ (fun x (m : x ∈ J.filter (fun x => x.q ≤ shellTop k)) =>
        ⟨(b x (mem_filter.mp m).1).1,(mem_filter.mp m).2,(b x (mem_filter.mp m).1).2.2⟩)
      have w := h k (jp.trans le) (J.filter (fun x => ¬x.q ≤ shellTop k)) (fun x m =>
        ⟨lt_of_not_ge (mem_filter.mp m).2,(b x (mem_filter.mp m).1).2⟩)
      apply (add_le_add v w).trans
      rw [pow_succ]
      exact le_of_eq (by ring)
  let k := max j (I.sup PrimitiveChar.q)
  apply (u k (le_max_left _ _) I (fun x m => ⟨(hi x m).1,
    ((le_sup (f := PrimitiveChar.q) m).trans (le_max_right j _)).trans (shell_cover k),(hi x m).2⟩)).trans
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
end
end LargeGaps
