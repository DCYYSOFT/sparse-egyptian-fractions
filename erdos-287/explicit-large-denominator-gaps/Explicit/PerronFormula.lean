import Explicit.PerronSeries
namespace Explicit.Perron
open Real MeasureTheory Distribution
noncomputable section
variable {η c X : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ}

def integrand (F : ℂ → ℂ) (η X : ℝ) (s : ℂ) := F s * Complex.exp (s*X) * kernel η s
def weighted (a : ℕ → ℂ) (η X : ℝ) := ∑' n : ℕ, a n * (taper η (log n-X):ℂ)

theorem formula (h : 1/2 ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10)
    (s : Summable (atom a c)) (e : ∀ t, (∑' n, atom a (atHeight c t) n) = F (atHeight c t)) :
    weighted a η X = ((2*π:ℝ)⁻¹) • ∫ t, integrand F η X (atHeight c t) := by
  have b : Summable fun n => ∫ t, ‖wave η c X a n t‖ := by
    simp_rw [wave_norm,integral_const_mul]
    exact s.norm.mul_right _
  have w (n : ℕ) : a n * (taper η (log n-X):ℂ) =
      ((2*π:ℝ)⁻¹) • ∫ t, wave η c X a n t := by
    rw [inversion h u p v]
    unfold wave
    rw [integral_const_mul,mul_smul_comm]
  have g (t : ℝ) : (∑' n, wave η c X a n t) = integrand F η X (atHeight c t) := by
    rw [wave_sum,e];rfl
  rw [weighted,tsum_congr w]
  simp_rw [Complex.real_smul]
  rw [tsum_mul_left,integral_tsum_of_summable_integral_norm
    (wave_int h u p v X a) b]
  simp_rw [g]

theorem norm_formula (h : 1/2 ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10)
    (s : Summable (atom a c)) (e : ∀ t, (∑' n, atom a (atHeight c t) n) = F (atHeight c t)) :
    ‖weighted a η X‖ ≤ ‖∫ t, integrand F η X (atHeight c t)‖ := by
  rw [formula h u p v s e,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [inv_le_one₀ (by positivity)]
  linarith [pi_gt_three]
end
end Explicit.Perron
