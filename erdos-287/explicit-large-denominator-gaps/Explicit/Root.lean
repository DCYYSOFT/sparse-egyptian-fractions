import Explicit.Transform
import Mathlib.Analysis.Real.Pi.Bounds
namespace Explicit
open Complex Finset
noncomputable section
def ratPoint (a b : ℤ) : ℂ := ⟨(a:ℝ)/10000000,(b:ℝ)/10000000⟩
def rootApprox := ratPoint 9709418 2393157

theorem phase_lipschitz (x y : ℝ) (d : |x-y| ≤ 1) :
    ‖exp (x*I)-exp (y*I)‖ ≤ 2*|x-y| := by
  have h : ‖((x-y:ℝ):ℂ)*I‖ = |x-y| := by rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have a : exp (x*I)-exp (y*I) = (exp (((x-y:ℝ):ℂ)*I)-1)*exp (y*I) := by
    rw [sub_mul,← exp_add,Complex.ofReal_sub,sub_mul,sub_add_cancel,one_mul]
  rw [a,norm_mul,norm_exp_ofReal_mul_I,mul_one]
  exact (norm_exp_sub_one_le (h.le.trans d)).trans_eq (by rw [h])

set_option maxHeartbeats 700000 in
theorem rational_phase : ‖exp ((0.241661:ℂ)*I) - rootApprox‖ ≤ 0.000001 := by
  let z := (0.241661:ℂ)*I
  have h : ‖z‖ = 0.241661 := by
    rw [show z = ((0.241661:ℝ):ℂ)*I by norm_num [z]]
    norm_num
  let p := ∑ m ∈ range 6, z ^ m / (m.factorial:ℂ)
  have e : ‖exp z - p‖ ≤ 0.0000005 := by
    apply le_trans (exp_bound (n := 6) (by rw [h]; norm_num) (by decide))
    rw [h]
    norm_num [Nat.factorial]
  have l : ‖p-rootApprox‖ ≤ 0.0000005 := by
    apply le_trans (norm_le_abs_re_add_abs_im _)
    norm_num [p,z,rootApprox,ratPoint,sum_range_succ,Nat.factorial,pow_succ,Complex.div_re,
      Complex.div_im,Complex.normSq_apply]
  exact (norm_sub_le_norm_sub_add_norm_sub _ p _).trans
    ((add_le_add e l).trans (by norm_num))

theorem root_error : ‖ZMod.stdAddChar (1:Freq)-rootApprox‖ ≤ 0.000002 := by
  have eq : ZMod.stdAddChar (1:Freq) = exp (((Real.pi/13:ℝ):ℂ)*I) := by
    simpa only [Int.cast_one] using (ZMod.stdAddChar_coe (N := 26) 1).trans
      (congrArg exp (by push_cast; ring : 2*(Real.pi:ℂ)*I*(↑(1:ℤ):ℂ)/(↑(26:ℕ):ℂ) =
        ((Real.pi/13:ℝ):ℂ)*I))
  have a : |Real.pi/13-0.241661| ≤ 0.0000005 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_lt_d6,Real.pi_gt_d6]
  rw [eq]
  have t : ((0.241661:ℝ):ℂ) = 0.241661 := by norm_num
  have u := phase_lipschitz _ _ (a.trans (by norm_num))
  rw [t] at u
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add u rational_phase).trans (by linarith))
end
end Explicit
