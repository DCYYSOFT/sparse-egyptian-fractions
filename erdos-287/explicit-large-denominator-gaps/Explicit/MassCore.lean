import Explicit.MomentRoom
import Explicit.IntegratedError
import Explicit.MeanIntegral
import Explicit.Concrete
namespace Explicit.Design
open Geometry LargeGaps Finset MeasureTheory Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

def massCore := (D.slice l).D^H * (D.slice l).retainedPart D.cut 0

theorem core_floor : (1/(H:ℝ)^3)^H/2 ≤ D.massCore l := by
  rw [div_eq_mul_one_div]
  have h := (D.slice l).retained_bounds D.cut D.dim_pos l (by decide : 0 ≤ 2)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ((D.slice l).d_floor D.large l) H)
    (by linarith [h.1]) (by norm_num) (pow_nonneg (D.slice l).d_pos.le _)

theorem I_eq (m : onset H ≤ M) : (D.energy m l).I =
    D.width*scale M/D.modulus * (D.multiplierAt H (log (scale M))⁻¹ * D.massCore l) := by
  change D.Z (scale M)*(D.slice l).D^H * (D.slice l).retainedPart D.cut 0 = _
  simp only [Z,multiplierAt,massCore,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem cap_core (m : onset H ≤ M) {X : ℝ} (p : 0 ≤ X) (h : X ≤ momentCap H) :
    10^20 * (2 * (log (scale M))^(-(3/8):ℝ)*X^2) ≤ D.massCore l := by
  apply le_trans _ ((cap_loss D.large m).trans (D.core_floor l))
  have u := D.log_pos_scale m
  gcongr

theorem mass_close {x y I : ℝ} (h : 0 < I)
    (u : 10^20*|x-y| ≤ I) (v : 10^20*|y-I| ≤ I) :
    |x/I-1| ≤ 0.000000000000000001 := by
  rw [div_sub_one h.ne',abs_div,abs_of_pos h,div_le_iff₀ h]
  linarith [abs_sub_le x y I]
end
end Explicit.Design
