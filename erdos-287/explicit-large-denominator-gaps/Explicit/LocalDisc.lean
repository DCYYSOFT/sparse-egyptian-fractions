import Explicit.BlaschkeCost
namespace Explicit.Distribution
open Metric
noncomputable section
variable {c a z : ℂ} {f : ℂ → ℂ} {M : ℝ}

structure LocalDisc (f : ℂ → ℂ) (c : ℂ) (M : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (closedBall c (3/2))
  bound : ∀ x ∈ closedBall c (3/2), ‖f x‖ < Real.exp M * ‖f c‖
  right : ∀ x ∈ closedBall c (3/2), 1 < x.re → f x ≠ 0

namespace LocalDisc
variable (D : LocalDisc f c M)
include D

theorem pos : 0 < M := by
  have b := D.bound c (mem_closedBall_self (by norm_num))
  by_contra! h
  exact b.not_ge (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr h))

theorem center : f c ≠ 0 := by
  have b := D.bound c (mem_closedBall_self (by norm_num))
  intro e
  simp [e] at b

theorem step (u : dist a c < 5/4) (v : f a = 0) :
    LocalDisc (peel f c a) c (M-1/10) := by
  have y : 6/5*‖f c‖ ≤ ‖peel f c a c‖ := peel_gain u v D.center
  refine ⟨peel_diff u D.diff,?_,?_⟩
  · intro w h
    refine (peel_le u v D.diff (fun z t => (D.bound z t).le) h).trans_lt ?_
    rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    have e := Real.add_one_le_exp (-(1/10))
    have b := mul_le_mul_of_nonneg_right e (norm_nonneg (peel f c a c))
    linarith [norm_pos_iff.mpr D.center]
  · intro w h l
    have p := D.right w h l
    have ne : w ≠ a := by rintro rfl;contradiction
    rw [peel_formula v ne]
    exact div_ne_zero (mul_ne_zero (mirror_ne u (mem_closedBall.mp h))
      (div_ne_zero p (sub_ne_zero.mpr ne))) (by norm_num)
end LocalDisc
end
end Explicit.Distribution
