import Explicit.Reciprocal
import Explicit.TailBound
import LargeGaps.PairSupport
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p N B : ℕ} (D : Design k H p) (l : 1940400 ≤ Real.log H)

theorem coeff_majorant (h : 1 < N) (x : Label k → ℕ) (u : ∀ i, 0 < x i) :
    |realCoeff (D.tailIntegral l) (Real.log N)⁻¹ x| ≤ ((N:ℝ)^delta)^2 * recip x := by
  by_cases e : realCoeff (D.tailIntegral l) (Real.log N)⁻¹ x = 0
  · rw [e,abs_zero]
    exact mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _)
  refine (coeff_bound (D.tail_bound l) h x u).trans ?_
  have a := narrow_prod (D.narrow_tail l) h x u e
  have t : 0 < ∏ i, (x i:ℝ) := prod_pos fun i _ => Nat.cast_pos.mpr (u i)
  rw [recip,prod_pow,prod_div_distrib,prod_const_one,← mul_pow,mul_one_div]
  exact one_le_pow₀ ((one_le_div t).mpr a)

theorem pair_sum (h : 1 < N) (B : ℕ) :
    ∑ f : D.poolAt B → Pick (Label k), |D.pairCoeff l N f| ≤
      ((N:ℝ)^delta)^4 * ((2:ℝ)^H)^2 := by
  let v := underlying (D.poolAt B)
  let j := fun f : D.poolAt B → Pick (Label k) => (side v f false,side v f true)
  have c : Fintype.card (Label k) = H := by simp [Label,Vertex,D.size]
  have z := recip_pairs (univ.image j)
  rw [sum_image (side_inj _).injOn,c] at z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ ((N:ℝ)^delta)^4))
  rw [mul_sum]
  apply sum_le_sum
  intro f _
  have m (b : Bool) := D.coeff_majorant l h (side v f b)
    (fun i => allocated_pos (underlying_prime _) _ _)
  rw [pairCoeff,abs_mul]
  refine (mul_le_mul (m false) (m true) (abs_nonneg _) ((abs_nonneg _).trans (m false))).trans ?_
  unfold v
  dsimp only
  exact le_of_eq (by ring)
end
end Explicit.Design
