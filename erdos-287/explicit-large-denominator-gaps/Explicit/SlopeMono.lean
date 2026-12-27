import Explicit.PairMain
namespace Explicit.Lattice
open Mark Real Finset
noncomputable section
variable {j m : ℕ} {s : ℝ}

theorem kink {x y z : ℝ} (h : x ≤ y) (e : 0 ≤ z) :
    max (1-(y+z)) 0 - max (1-(y+z)-z) 0 ≤ max (1-y) 0-max (1-y-z) 0 ∧
    max (1-y) 0-max (1-y-z) 0 ≤ max (1-x) 0-max (1-x-z) 0 := by
  suffices a : ∀ a b : ℝ, a ≤ b → max (1-b) 0-max (1-b-z) 0 ≤
      max (1-a) 0-max (1-a-z) 0 from ⟨a _ _ (by linarith),a _ _ h⟩
  intro a b u
  simp only [max_def]
  split_ifs <;> linarith

theorem slope_mono (p : 0 < j) (q : 0 < m) (h : eps < s) :
    Antitone (slope j m s) := by
  intro i k a
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold profile ramp
  rw [← intervalIntegral.integral_sub (ramp_int j h _) (ramp_int j h _),
    ← intervalIntegral.integral_sub (ramp_int j h _) (ramp_int j h _)]
  refine intervalIntegral.integral_mono_on (by linarith [eps_pos] : s-eps ≤ s)
    ((ramp_int j h _).sub (ramp_int j h _)) ((ramp_int j h _).sub (ramp_int j h _)) ?_
  intro t u
  have y : 0 < t := by linarith [u.1]
  have v : (0:ℝ) < m := Nat.cast_pos.mpr q
  simp only [← mul_sub,Nat.cast_add_one,add_div,← sub_sub]
  exact mul_le_mul_of_nonneg_left (kink (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) v.le) y.le) (by positivity)).2 (mix_pos p s t)
end
end Explicit.Lattice
