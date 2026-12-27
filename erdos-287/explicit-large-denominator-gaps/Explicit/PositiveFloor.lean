import Explicit.EnergyFloor
namespace Explicit.Slice
open Real
noncomputable section
variable {k H : ℕ} (s : Slice (unitLength H) (cutoff H))

theorem energy_floor (C : SoftCut) (h : 10000 ≤ H) (m : 26*k = H)
    (p : 0 < H) (l : 1940400 ≤ log H) {Z : ℝ} (z : 0 < Z) :
    let E := s.energy C p l z
    let u := Z * exp (-((H:ℝ)^5))
    u ≤ E.I ∧ u ≤ E.J ∧ u ≤ E.K := by
  intro E u
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have a : (0:ℝ) < H := by linarith
  have t : 1/(H:ℝ) ≤ 1 := (div_le_iff₀ a).mpr (by linarith)
  have b : 1/(H:ℝ) ≤ E.profile.beta := s.profile_floor m (by omega) l
  have g : (1/(H:ℝ))^2 ≤ 1/H := by nlinarith [one_div_pos.mpr a]
  have d := mul_le_mul_of_nonneg_left (s.log_floor h l) z.le
  have f : u ≤ E.base * (1/(H:ℝ))^2 * 0.999999999999999999 := by
    change u ≤ Z*s.D^H * _ * _
    unfold u
    linarith only [d]
  have ch {x y : ℝ} (xg : Concentrated x) (yg : (1/(H:ℝ))^2 ≤ y) :
      u ≤ E.base*x*y := by
    refine f.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left xg.1 E.pos.le) yg (sq_nonneg _)
      (mul_nonneg E.pos.le xg.pos.le)
  exact ⟨by simpa [Energy.I] using ch E.ci (g.trans t),
    ch E.cj (g.trans b), ch E.ct (pow_le_pow_left₀ (by positivity) b 2)⟩
end
end Explicit.Slice
