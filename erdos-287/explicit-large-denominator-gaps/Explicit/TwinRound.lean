import Explicit.TwinExpand
import Explicit.SharpRounding
namespace Explicit.Design
open Geometry Real Finset LargeGaps
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N k H p B : ℕ}
variable (D : Design k H p) (e : ι → Label k) (A C : (ι → ℝ) → ℝ)
theorem twin_round (u : Function.Injective e) (h : D.ceiling N ≤ B) :
    |(∑ n ∈ D.grid N, D.pairedAt e A C N n) - D.width*N/D.modulus *
      pairedMean false (D.poolAt B) A C (log N)⁻¹| ≤
      2 * ∑ f : D.poolAt B → Pick ι, |twin (D.poolAt B) A C N f| := by
  classical
  have g := D.twin_expand e A C u h (fun _ => 1)
  simp only [mul_one] at g
  rw [g,pairedMean,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro f _
  let q := jointMod (underlying (D.poolAt B)) f
  have eq : D.width*N/D.modulus * ((denom false q:ℝ)⁻¹ * twin (D.poolAt B) A C N f) =
      twin (D.poolAt B) A C N f * (D.width*N/(D.modulus*q:ℕ)) := by
    simp only [denom,Bool.false_eq_true,ite_false,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  erw [eq,← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (D.pulled_count e f N) (abs_nonneg _)
end
end Explicit.Design
