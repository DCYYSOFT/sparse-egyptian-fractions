import Explicit.Controlled
namespace Explicit
open FourierTransform LargeGaps
noncomputable section
variable {H : ℕ}

theorem cap_product (h : 10000 ≤ H) :
    lineCap H (130*H)*(lineCap H 2^H +
      H*(lineCap H (128*H+2)*lineCap H 2^(H-1))) ≤ (H:ℝ)^(8000*H) := by
  have p : (10000:ℝ) ≤ H := by exact_mod_cast h
  have b : (1:ℝ) ≤ H := by linarith
  have g : lineCap H (130*H) ≤ (H:ℝ)^(3000*H) :=
    pow_le_pow_right₀ b (by omega : 20*(130*H+3) ≤ 3000*H)
  have a : lineCap H 2^H ≤ (H:ℝ)^(100*H) := by rw [lineCap,← pow_mul]
  have r : lineCap H 2^(H-1) ≤ (H:ℝ)^(100*H) := (pow_le_pow_right₀
    (show 1 ≤ lineCap H 2 from one_le_pow₀ b) (Nat.sub_le H 1)).trans a
  have t : lineCap H (128*H+2) ≤ (H:ℝ)^(3000*H) :=
    pow_le_pow_right₀ b (by omega : 20*(128*H+2+3) ≤ 3000*H)
  have z := mul_le_mul g (add_le_add a (mul_le_mul_of_nonneg_left (mul_le_mul t r
    (by unfold lineCap;positivity) (by positivity)) (Nat.cast_nonneg H)))
    (by unfold lineCap;positivity) (by positivity)
  refine z.trans ?_
  rw [mul_add,mul_left_comm _ (H:ℝ),← pow_add,← pow_add,← pow_succ']
  have u : (H:ℝ)^(3000*H+100*H) ≤ (H:ℝ)^(7000*H) := pow_le_pow_right₀ b (by omega)
  have v : (H:ℝ)^(3000*H+(3000*H+100*H)+1) ≤ (H:ℝ)^(7000*H) := pow_le_pow_right₀ b (by omega)
  refine (add_le_add u v).trans ?_
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ H)
    (show 0 ≤ (H:ℝ)^(7000*H) by positivity)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ b (by omega : 7000*H+1 ≤ 8000*H)

theorem combined_sharp (h : 10000 ≤ H) (f g : Controlled H) :
    lineCost (𝓕⁻ (embed g.toSmoothLine)) (130*H) * tensorCost (𝓕⁻ (embed f.toSmoothLine)) H ≤
      (H:ℝ)^(8000*H) := by
  have a := cost_of_controlled g h (by omega : 130*H+2 ≤ 1000*H)
  have b := cost_of_controlled f h (by omega : 2+2 ≤ 1000*H)
  have c := cost_of_controlled f h (by omega : 128*H+2+2 ≤ 1000*H)
  apply le_trans _ (cap_product h)
  unfold tensorCost
  have p := inflation_nn (𝓕⁻ (embed f.toSmoothLine)) 2
  have q := inflation_nn (𝓕⁻ (embed f.toSmoothLine)) (128*H+2)
  have u : ∀ n, 0 ≤ lineCap H n := fun n => by unfold lineCap;positivity
  exact mul_le_mul a (add_le_add (pow_le_pow_left₀ p b H)
    (mul_le_mul_of_nonneg_left (mul_le_mul c (pow_le_pow_left₀ p b (H-1))
      (pow_nonneg p _) (u _)) (Nat.cast_nonneg H)))
    (add_nonneg (pow_nonneg p _) (mul_nonneg (Nat.cast_nonneg H)
      (mul_nonneg q (pow_nonneg p _)))) (u _)

theorem combined_cost (h : 10000 ≤ H) (f g : Controlled H) :
    lineCost (𝓕⁻ (embed g.toSmoothLine)) (130*H) * tensorCost (𝓕⁻ (embed f.toSmoothLine)) H ≤
      momentCap H := by
  have p : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  exact (combined_sharp h f g).trans (pow_le_pow_right₀ p (by omega : 8000*H ≤ 2000000*H))
end
end Explicit
