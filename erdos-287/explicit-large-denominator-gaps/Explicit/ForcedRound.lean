import Explicit.ForcedExpand
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p N B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))

theorem forced_round (a : ¬q.val ∣ D.modulus) (h : D.ceiling N ≤ B)
    (A : (Fin (H-2) ⊕ Fin 2 → ℝ) → ℝ)
    (g : ∀ n, q.val ∣ D.F n (e (.inr i)) →
      LargeGaps.sieveSum (D.forcedPull e i q.val n) A (log N)⁻¹ =
      LargeGaps.sieveSum (D.pulled e n) (D.sheet l e R) (log N)⁻¹) :
    |D.forcedSum l e R i N q.val - D.width*N/D.modulus/q.val *
      signedMean false ((D.poolAt B).erase q) A (log N)⁻¹| ≤
      2 * ∑ f : (D.poolAt B).erase q → Pick (Fin (H-2) ⊕ Fin 2),
        |twin ((D.poolAt B).erase q) A A N f| := by
  classical
  rw [D.forced_expand l e R i q a h A g,signedMean,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro f _
  let S := (D.poolAt B).erase q
  let r := jointMod (underlying S) f
  have eq : D.width*N/D.modulus/q.val * ((denom false r:ℝ)⁻¹ * twin S A A N f) =
      twin S A A N f * (D.width*N/(D.modulus*q.val*r:ℕ)) := by
    simp only [denom,Bool.false_eq_true,ite_false,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  erw [eq,← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (D.erase_count e q f (e (.inr i)) a N) (abs_nonneg _)
end
end Explicit.Design
