import Explicit.ShortProbe
namespace Explicit.SieveBound
open LargeGaps Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section
variable {l r D : ℕ}
theorem sharp_vaughan (p : 0 < r) (t : 0 < D) (j : D ≤ l)
    (x : PrimitiveChar) (ne : x.χ ≠ 1) :
    ‖probeAt l r vonMangoldt x‖ / x.q ≤ 4*(D:ℝ)^2*Real.log r +
      ‖probeAt l r (longMu D * longLambda D) x‖ / x.q := by
  let s := afCut D (μ : ArithmeticFunction ℝ)
  let f := afCut D vonMangoldt
  have a : probeAt l r f x = 0 := by
    unfold probeAt block
    apply sum_eq_zero
    intro n v
    have e : f n = 0 := ite_eq_right (not_le.mpr (j.trans_lt (mem_Ioc.mp v).1))
    simp [afVal,e]
  have b := short_probe (D := D) l s log x ne p zero_le_one
    (fun n _ => cut_mu_abs D n) (fun n e => ite_eq_right (not_le.mpr e))
    log_nat_mono (fun _ hn => log_nat_nn hn)
  have c := short_probe (D := D*D) l (s*f) ζ x ne p (Real.log_natCast_nonneg r)
    (fun n hn => (cut_mixed D n).trans (Real.log_le_log
      (by exact_mod_cast (mem_Ioc.mp hn).1 : (0:ℝ)<n) (Nat.cast_le.mpr (mem_Ioc.mp hn).2)))
    (fun _ e => cut_product _ _ e) zeta_nat_mono
    (fun _ hn => by rw [zeta_nz (mem_Icc.mp hn).1]; norm_num)
  rw [zeta_nz p,Nat.cast_mul,mul_one] at c
  rw [log_apply,mul_one] at b
  have v : vonMangoldt = f+s*log-s*f*ζ+longMu D*longLambda D := vaughan_split D
  have q : 0 ≤ (x.q:ℝ) := by positivity
  conv_lhs => rw [v,probeAt_add,probeAt_sub,probeAt_add,a,zero_add]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) q).trans ?_
  rw [add_div,add_div]
  apply add_le_add_left
  have w : (D:ℝ) ≤ (D:ℝ)*D := by exact_mod_cast Nat.le_mul_of_pos_right D t
  linarith only [b,c,mul_le_mul_of_nonneg_right w (Real.log_natCast_nonneg r)]
end
end Explicit.SieveBound
