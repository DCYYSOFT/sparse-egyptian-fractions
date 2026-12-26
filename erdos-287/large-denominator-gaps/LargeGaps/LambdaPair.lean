import LargeGaps.ShortProduct
namespace LargeGaps
open Finset ArithmeticFunction
open scoped SchwartzMap
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N X D R : ℕ} {I : Finset PrimitiveChar} {C : ℝ}

def blockCost (ψ : 𝓢(ℝ,ℂ)) (X U : ℕ) (A B : ℝ) :=
  ((Nat.log 2 U:ℝ)+1)*(waveL1 ψ*(A*B*(2*X)))

theorem lambda_pair (h : closedWindow ψ N X) (l : lowWindow ψ N (D*D)) (d : D ≤ X)
    (q : ∀ x ∈ I, x.q ≤ R) (cp : 0 ≤ C) (u : BlockControl I X (afVal (longLambda D)) C) :
    meanProbe ψ N X I (vonMangoldt*vonMangoldt) ≤
      blockCost ψ X X C C + 2*blockCost ψ X D (R*16) C := by
  let f := afCut D vonMangoldt
  let g := longLambda D
  have e : vonMangoldt*vonMangoldt = g*g + (f*g + f*vonMangoldt) := by
    unfold g longLambda f
    ring
  have a : meanProbe ψ N X I (g*g) ≤ blockCost ψ X X C C :=
    mean_convolution g g h le_rfl (fun n m => by have := mem_Ioc.mp m; omega) cp cp u u
  have b : meanProbe ψ N X I (f*g) ≤ blockCost ψ X D (R*16) C :=
    mean_convolution f g h d (cut_zero _) (by positivity) cp (short_lambda_control q D X) u
  rw [e,two_mul]
  apply (mean_add _ _ _ _ _ _).trans
  apply add_le_add a
  apply (mean_add _ _ _ _ _ _).trans
  exact add_le_add b ((drop_short_product vonMangoldt vonMangoldt l).le.trans b)

theorem vaughan_pair (h : closedWindow ψ N X) (d : R^4 ≤ D)
    (q : ∀ x ∈ I, x.q ≤ R) (cp : 0 ≤ C) (u : BlockControl I X (afVal (longLambda D)) C) :
    meanProbe ψ N X I (longMu D*longLambda D) ≤
      blockCost ψ X X (2*(1+Real.log X)^2) C :=
  mean_convolution _ _ h le_rfl (fun n m => by have := mem_Ioc.mp m; omega)
    (by positivity) cp (mu_control q d X) u
end
end LargeGaps
