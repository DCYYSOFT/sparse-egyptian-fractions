import LargeGaps.TypeWeights
namespace LargeGaps
open Finset ArithmeticFunction
open scoped SchwartzMap ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N X D R : ℕ} {I : Finset PrimitiveChar} {C K : ℝ}

theorem vaughan_mean (h : closedWindow ψ N X) (l : lowWindow ψ N D)
    (dp : 0 < D) (d : D*D ≤ X) (r : R^4 ≤ D)
    (q : ∀ x ∈ I, x.q ≤ R) (ne : ∀ x ∈ I, x.χ ≠ 1)
    (cp : 0 ≤ C) (u : BlockControl I X (afVal (longLambda D)) C)
    (kp : 0 < K) (t : TypeOne ψ K) :
    meanProbe ψ N X I vonMangoldt ≤
      2*K*(R:ℝ)^3*D^2*(1+Real.log X)^2 + blockCost ψ X X (2*(1+Real.log X)^2) C := by
  have dd := Nat.le_mul_of_pos_right D dp
  have xp := dp.trans_le (dd.trans d)
  have lp := Real.log_nonneg (by exact_mod_cast xp : (1:ℝ) ≤ X)
  let s := afCut D (μ : ArithmeticFunction ℝ)
  let f := afCut D vonMangoldt
  have a : meanProbe ψ N X I f = 0 := by
    apply sum_eq_zero
    intro x _
    rw [probe_short f x l (fun _ p => ite_eq_right (not_le.mpr p)),norm_zero]
  have b := t xp (dd.trans d) h q ne s log 1 zero_le_one (fun n _ => cut_mu_abs _ n)
    (fun m hm _ _ => Or.inl (cut_zero _ _ hm)) log_nat_mono (fun _ hn => log_nat_nn hn)
  have b' := t xp d h q ne (s*f) ζ (Real.log X) lp (fun n hn =>
    (cut_mixed D n).trans (Real.log_le_log
      (by exact_mod_cast (mem_Ioc.mp hn).1 : (0:ℝ)<n) (Nat.cast_le.mpr ((mem_Ioc.mp hn).2.trans d))))
    (fun _ m _ _ => Or.inl (cut_product _ _ (mem_Ioc.mp m).1)) zeta_nat_mono
    (fun _ hn => by rw [zeta_nz (mem_Icc.mp hn).1]; norm_num)
  rw [zeta_nz xp,Nat.cast_mul,mul_one] at b'
  rw [log_apply,mul_one] at b
  have v : vonMangoldt = f+s*log-s*f*ζ+longMu D*longLambda D := vaughan_split D
  conv_lhs => arg 5; rw [v]
  apply (mean_add _ _ _ _ _ _).trans
  apply add_le_add _ (vaughan_pair h r q cp u)
  apply (mean_sub _ _ _ _ _ _).trans
  apply (add_le_add ((mean_add _ _ _ _ _ _).trans (add_le_add a.le b)) b').trans
  have y : (D:ℝ) ≤ (D:ℝ)*D := by exact_mod_cast dd
  have z := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ K*(R:ℝ)^3*(1+Real.log X)*Real.log X)
  nlinarith only [z,show 0 ≤ K*(R:ℝ)^3*D^2*(1+Real.log X) by positivity]
end
end LargeGaps
