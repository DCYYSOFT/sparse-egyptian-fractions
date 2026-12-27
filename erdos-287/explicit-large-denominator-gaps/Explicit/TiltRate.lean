import Explicit.Tilted
namespace Explicit.Smoothing
open Real
variable {a r : ℝ} {H : ℕ}

theorem tilt_rate (h : 10000 ≤ H) (u : 0 < a) (v : 1 ≤ r) (f : 1/(H:ℝ)^3 ≤ a) :
    1+(10*↑(1000*H:ℕ)/a + 4*↑(1000*H:ℕ)/(a*r-a*(r/2))) ≤ (H:ℝ)^10 := by
  have p : (10000:ℝ) ≤ H := by exact_mod_cast h
  have q : (0:ℝ) < H := by linarith
  have m : a/2 ≤ a*r-a*(r/2) := by nlinarith
  have b := div_le_div_of_nonneg_left (show 0 ≤ (4:ℝ)*↑(1000*H:ℕ) by positivity)
    (by positivity : 0 < a/2) m
  have c := (div_le_iff₀ (by positivity : 0 < (H:ℝ)^3)).mp f
  have z : 1+(10*↑(1000*H:ℕ)/a + 4*↑(1000*H:ℕ)/(a/2)) ≤ 1+18000*(H:ℝ)^4 := by
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left c q.le]
  refine (add_le_add le_rfl (add_le_add le_rfl b)).trans (z.trans ?_)
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ (H:ℝ)) (by decide : 6 ≤ 10))
  linarith [one_le_pow₀ (by linarith : 1 ≤ (H:ℝ)) (n := 4),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) p 2)
      (by positivity : 0 ≤ (H:ℝ)^4)]
end Explicit.Smoothing
