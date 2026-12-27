import Explicit.CompactLine
namespace Explicit
open MeasureTheory FourierTransform LargeGaps Real
noncomputable section
variable {H n : ℕ}

structure Controlled (H : ℕ) extends SmoothLine where
  support : ∀ x, 1 < |x| → f x = 0
  bounds : ∀ j ≤ 1000*H, ∀ x, |x| ≤ 1 → |iteratedDeriv j f x| ≤ 6*((H:ℝ)^10)^j

def lineCap (H n : ℕ) := (H:ℝ)^(20*(n+3))

theorem cost_of_controlled (u : Controlled H) (h : 10000 ≤ H) (a : n+2 ≤ 1000*H) :
    lineCost (𝓕⁻ (embed u.toSmoothLine)) n ≤ lineCap H n := by
  have p : (10000:ℝ) ≤ H := by exact_mod_cast h
  have b : (1:ℝ) ≤ H := by linarith
  have r := derivative_integral u.toSmoothLine u.support (n+2) (u.bounds _ a)
  have z := derivative_integral u.toSmoothLine u.support 0 (u.bounds _ (Nat.zero_le _))
  simp only [iteratedDeriv_zero,pow_zero,mul_one] at z
  have g : (∫ x, ‖embed u.toSmoothLine x‖) ≤ 2*(6*((H:ℝ)^10)^(n+2)) :=
    z.trans (by linarith [one_le_pow₀ (one_le_pow₀ b (n := 10)) (n := n+2)])
  refine (line_cost_bound _ (u.compact.comp_left (show Complex.ofReal 0 = 0 by simp)) n g r).trans ?_
  calc
    _ = (2:ℝ)^(n+2) * (((H:ℝ)^10)^(n+2)) * (12*π) := by ring
    _ ≤ (H:ℝ)^(n+2) * (((H:ℝ)^10)^(n+2)) * H := by
      have t : 12*π ≤ H := by linarith [pi_lt_four]
      gcongr
      linarith
    _ ≤ lineCap H n := by
      rw [← pow_mul,← pow_add,← pow_succ]
      exact pow_le_pow_right₀ b (by omega : n+2+10*(n+2)+1 ≤ 20*(n+3))
end
end Explicit
