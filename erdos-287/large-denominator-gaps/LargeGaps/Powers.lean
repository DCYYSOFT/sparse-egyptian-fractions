import LargeGaps.FixedAP
namespace LargeGaps
open Finset Filter Chebyshev
open scoped Topology

theorem remove_powers {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) (a : ℕ → ℕ) (main : ℕ → ℝ) :
    ∑ q ∈ Icc 1 Q, |thetaAP q (a q) x - main q| ≤
      (∑ q ∈ Icc 1 Q, |psiAP q (a q) x - main q|) +
        Q * (2*Real.sqrt x * Real.log x) := by
  have h : ∀ q ∈ Icc 1 Q, |thetaAP q (a q) x - main q| ≤
      |psiAP q (a q) x - main q| + 2*Real.sqrt x * Real.log x := by
    intro q _
    have u := prime_power_error q (a q) x
    have v := (u.2.trans (psi_sub_theta_le hx))
    have p := le_abs_self (psiAP q (a q) x - main q)
    have n := neg_le_abs (psiAP q (a q) x - main q)
    exact abs_le.mpr ⟨by linarith [u.1],by linarith [u.1]⟩
  simpa [sum_add_distrib] using sum_le_sum h

theorem powers_negligible {ρ : ℝ} (hρ : ρ < 1/2) (H : ℕ) :
    Tendsto (fun x : ℝ => x^ρ * (2*Real.sqrt x*Real.log x) * Real.log x^H / x)
      atTop (𝓝 0) := by
  have a := (isLittleO_log_rpow_rpow_atTop (H+1 : ℕ)
    (show (0 : ℝ) < 1/2-ρ by linarith)).tendsto_div_nhds_zero
  have h := a.const_mul 2
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  change 2 * ((Real.log x)^((H+1:ℕ):ℝ) / x^(1/2-ρ)) = _
  have e : x^(1/2-ρ) = x/(x^ρ*Real.sqrt x) := by
    rw [eq_div_iff (by positivity), Real.sqrt_eq_rpow,← Real.rpow_add hx,← Real.rpow_add hx]
    rw [show (1/2-ρ)+(ρ+1/2) = 1 by ring,Real.rpow_one]
  rw [Real.rpow_natCast,pow_succ,e]
  field_simp
end LargeGaps
