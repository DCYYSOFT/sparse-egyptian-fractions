import Explicit.CorrectionBound
import LargeGaps.Density
import LargeGaps.Waves
namespace Explicit.Local
open LargeGaps Finset Real
noncomputable section
variable {ι : Type*} {q H : ℕ} {t w : ℝ}

theorem wave_dist (p : 0 < q) {z : ℂ} (r : 0 ≤ z.re) (a : 0 ≤ t) (h : t*‖z‖ ≤ w) :
    ‖1-pWave q z t‖ ≤ 2*w*log q := by
  have b : 0 ≤ log q := log_natCast_nonneg _
  have u : ‖Complex.log q * (-(t:ℂ)*z)‖ ≤ w * log q := by
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_of_nonneg a,
      ← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg q),
      Complex.norm_of_nonneg b,mul_comm]
    exact mul_le_mul_of_nonneg_right h b
  by_cases g : w*log q ≤ 1
  · rw [pWave,Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'),norm_sub_rev]
    linarith [Complex.norm_exp_sub_one_le (u.trans g)]
  · linarith [norm_sub_le (1:ℂ) (pWave q z t),norm_one (α := ℂ),pWave_bound p r a]

theorem prime_ratio (s : Finset ι) (x y : ι → ℂ) (p : Above (H^2)) (b : 10000 ≤ H)
    (m : s.card ≤ H) (a : 0 ≤ t) (v : 0 ≤ w)
    (hx : ∀ i ∈ s, 0 ≤ (x i).re) (hy : ∀ i ∈ s, 0 ≤ (y i).re)
    (z : ∀ i ∈ s, t*‖x i‖ ≤ w) :
    ‖ratioAt s (phases x t p) (phases y t p) H (1/p.val)-1‖ ≤
      640*H^2*w*(log p.val/(p.val:ℝ)^2) := by
  have c : (H:ℝ)*(1/p.val) ≤ 1/100 := by
    rw [mul_one_div,div_le_div_iff₀ (by exact_mod_cast p.property.1.pos) (by norm_num),one_mul]
    exact_mod_cast (show H*100 ≤ p.val by nlinarith [p.property.2])
  refine (ratio_bound s _ _ (by exact_mod_cast m : (s.card:ℝ) ≤ H)
    (by positivity) (above_half p) (by exact_mod_cast (by omega : 2 ≤ H)) c
    (fun i g => pWave_bound p.property.1.pos (hx i g) a)
    (fun i g => pWave_bound p.property.1.pos (hy i g) a)
    (mul_nonneg (by positivity) (log_natCast_nonneg p.val) : 0 ≤ 2*w*log p.val)
    (fun i g => wave_dist p.property.1.pos (hx i g) a (z i g))).trans ?_
  exact le_of_eq (by ring)
end
end Explicit.Local
