import LargeGaps.Extrema
namespace LargeGaps
open Finset
theorem mean_divisor (S : Finset ℕ) (w f : ℕ → ℝ) (c : ℝ) :
    mean S w (fun n => f n / c) = mean S w f / c := by
  simp only [mean, div_eq_mul_inv,← mul_assoc,sum_mul]

theorem scaled_first (S : Finset ℕ) (w f : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (b : ℝ) :
    k * mean S w (fun n => f n / (k*b)) = mean S w f / b := by
  rw [mean_divisor,← div_div]
  field_simp

theorem scaled_pair (S : Finset ℕ) (w f g : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (b : ℝ) :
    (k:ℝ)^2 * mean S w (fun n => (f n / (k*b)) * (g n / (k*b))) =
      mean S w (fun n => f n*g n) / b^2 := by
  simp only [div_mul_div_comm,← sq, mean_divisor,mul_pow]
  have p : (0:ℝ)<k := by exact_mod_cast hk
  rw [← div_div]
  field_simp

theorem scaled_square (S : Finset ℕ) (w f : ℕ → ℝ) (c : ℝ) :
    mean S w (fun n => (f n / c)^2) = mean S w (fun n => f n^2) / c^2 := by
  simp only [div_pow,mean_divisor]
end LargeGaps
