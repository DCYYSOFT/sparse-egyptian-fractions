import LargeGaps.SelbergWeights
namespace LargeGaps
open Finset ArithmeticFunction
open scoped SchwartzMap ArithmeticFunction.Moebius
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N X T D R : ℕ} {I : Finset PrimitiveChar} {C K : ℝ}

theorem selberg_far (h : closedWindow ψ N X) (xp : 0 < X) (tp : 0 < T)
    (q : ∀ x ∈ I, x.q ≤ R) (ne : ∀ x ∈ I, x.χ ≠ 1)
    (kp : 0 < K) (t : TypeOne ψ K) :
    meanProbe ψ N X I (logTail T*μ) ≤ K*(R:ℝ)^3*(X/T:ℕ)*(1+Real.log X)*Real.log X^2 := by
  rw [mul_comm]
  have a := t xp (Nat.div_le_self X T) h q ne μ (logTail T) 1 zero_le_one
    (fun n _ => by rw [intCoe_apply]; exact_mod_cast (abs_moebius_le_one (n := n)))
    (fun m hm n _ => by
      by_cases d : n ≤ T
      · exact Or.inr (Or.inl (by rw [tail_value,ite_eq_left d]))
      exact Or.inr (Or.inr (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul tp).mp (mem_Ioc.mp hm).1)
        (Nat.mul_le_mul_left m (le_of_not_ge d)))))
    (tail_mono _ _) (fun _ _ => tail_nn _ _)
  rw [mul_one,tail_value] at a
  have l := Real.log_nonneg (by exact_mod_cast xp : (1:ℝ) ≤ X)
  apply a.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split <;> simp [sq_nonneg]

theorem selberg_mean (h : closedWindow ψ N X) (l : lowWindow ψ N (D*D))
    (e : lowWindow ψ N (T*R^4)) (dp : 0 < D) (d : D ≤ X) (tp : 0 < T) (tx : T ≤ X)
    (q : ∀ x ∈ I, x.q ≤ R) (ne : ∀ x ∈ I, x.χ ≠ 1)
    (cp : 0 ≤ C) (u : BlockControl I X (afVal (longLambda D)) C)
    (kp : 0 < K) (t : TypeOne ψ K) :
    meanProbe ψ N X I (logDerivAF vonMangoldt) ≤
      (blockCost ψ X T (R*Real.log T^2) 2 +
        K*(R:ℝ)^3*(X/T:ℕ)*(1+Real.log X)*Real.log X^2) +
      (blockCost ψ X X C C + 2*blockCost ψ X D (R*16) C) := by
  have z : logDerivAF vonMangoldt =
      (afCut T (logDerivAF log)*μ + logTail T*μ) - vonMangoldt*vonMangoldt := by
    rw [logTail,sub_mul,add_sub_cancel,← selberg_symmetry,add_sub_cancel_right]
  rw [z]
  apply (mean_sub _ _ _ _ _ _).trans
  apply add_le_add _ (lambda_pair h l d q cp u)
  apply (mean_add _ _ _ _ _ _).trans
  apply add_le_add _ (selberg_far h (dp.trans_le d) tp q ne kp t)
  rw [drop_short_product _ _ e]
  exact mean_convolution _ _ h tx (cut_zero _) (by positivity) (by norm_num)
    (sq_control q T X) (plain_mu_control q X)
end
end LargeGaps
