import Explicit.SlopeCost
namespace Explicit.Mark
open Real Smoothing
open scoped ContDiff
noncomputable section
structure RampData where
  edge : ℝ
  stretch : ℝ
  lower : 1/101 ≤ edge-eps
  upper : edge ≤ 1
  base : 1 ≤ stretch
  cap : stretch ≤ 10^70

namespace RampData
variable (r : RampData) {j n : ℕ} {x : ℝ}

theorem pos : 0 < r.stretch := zero_lt_one.trans_le r.base
theorem valid : eps < r.edge := by linarith [r.lower]
def normalized (j : ℕ) (x : ℝ) := slopeMass j r.edge (r.stretch*x)/101
def line (j : ℕ) (x : ℝ) := exp x * (step 0 1 j (-x) * r.normalized j x)
theorem normalized_diff (p : 0 < j) : ContDiff ℝ ∞ (r.normalized j) := by
  have g := slope_smooth p r.valid
  unfold normalized
  fun_prop

theorem line_diff (p : 0 < j) : ContDiff ℝ ∞ (r.line j) :=
  contDiff_exp.mul (((step_diff _ _ _).comp contDiff_id.neg).mul (r.normalized_diff p))

theorem line_support (p : 0 < j) (x : ℝ) (t : 1 < |x|) : r.line j x = 0 := by
  unfold line normalized
  rcases lt_abs.mp t with h|h
  · rw [slope_end p (r.upper.trans (h.le.trans (le_mul_of_one_le_left
      (by linarith : 0 ≤ x) r.base))),zero_div,mul_zero,mul_zero]
  · rw [step_zero zero_lt_one p (by linarith : 1 ≤ -x),zero_mul,mul_zero]

theorem line_cost (p : 0 < j) (u : n ≤ j) (m : |x| ≤ 1) :
    |iteratedDeriv n (r.line j) x| ≤ 3*(1+(4*j+10^97*j))^n := by
  have h : ContDiff ℝ ∞ (fun t => step 0 1 j (-t)) :=
    (step_diff _ _ _).comp contDiff_id.neg
  have a (i : ℕ) (v : i ≤ n) :
      |iteratedDeriv i (fun t => step 0 1 j (-t)) x| ≤ 1*(4*j:ℝ)^i := by
    rw [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow]
    simpa using step_deriv zero_lt_one p (v.trans u) (-x)
  have b (i : ℕ) (v : i ≤ n) :
      |iteratedDeriv i (fun t => step 0 1 j (-t)*r.normalized j t) x| ≤
        1*(4*j+10^97*j:ℝ)^i := by
    have t := product_deriv h.contDiffAt (r.normalized_diff p).contDiffAt
      (fun k w => a k (w.trans v))
      (fun k w => (scaled_cost p (w.trans (v.trans u)) r.lower r.pos r.cap x).trans_eq (one_mul _).symm)
    rwa [mul_one] at t
  have g (i : ℕ) (_ : i ≤ n) : |iteratedDeriv i exp x| ≤ 3*(1:ℝ)^i := by
    have e := iteratedDeriv_exp_const_mul i 1
    simp only [one_mul,one_pow] at e
    rw [e,one_pow,mul_one,abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr (abs_le.mp m).2).trans exp_one_lt_three.le
  have t := product_deriv contDiff_exp.contDiffAt
    (h.mul (r.normalized_diff p)).contDiffAt g b
  rw [mul_one] at t
  exact t
end RampData
end
end Explicit.Mark
