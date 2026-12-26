import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import LargeGaps.Bessel
namespace LargeGaps
open Finset
noncomputable section
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem char_block (h : χ ≠ 1) (N : ℕ) :
    (∑ n ∈ range q, χ ((N+n:ℕ):ZMod q)) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => χ ((N+n:ℕ):ZMod q))]
  apply Eq.trans _ (MulChar.sum_eq_zero_of_ne_one h)
  apply Fintype.sum_equiv ((ZMod.finEquiv q).toEquiv.trans (Equiv.addLeft (N:ZMod q)))
  intro i
  rw [Nat.cast_add]
  congr 2
  cases q with
  | zero => exact Fin.elim0 i
  | succ q => exact Fin.cast_val_eq_self i

theorem char_prefix (h : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n:ZMod q)‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hp := NeZero.pos q
    by_cases t : q ≤ N
    · have eq := sum_range_add (fun n => χ (n:ZMod q)) (N-q) q
      rw [Nat.sub_add_cancel t,char_block h,add_zero] at eq
      rw [eq]
      exact ih _ (by omega)
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun (n : ℕ) _ => χ.norm_le_one (n:ZMod q))).trans
    simpa using (show (N:ℝ) ≤ q by exact_mod_cast le_of_not_ge t)

theorem char_interval (h : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, χ (n:ZMod q)‖ ≤ 2*q := by
  rcases le_total a b with t|t
  · rw [show Ioc a b = Ico (a+1) (b+1) by ext; simp,sum_Ico_eq_sub _ (Nat.succ_le_succ t),two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (char_prefix h _) (char_prefix h _))
  rw [Ioc_eq_empty (not_lt.mpr t),sum_empty,norm_zero]
  positivity
end
end LargeGaps
