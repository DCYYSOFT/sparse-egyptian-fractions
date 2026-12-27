import Explicit.KernelSize
import Explicit.HighRoom
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p) (A : Spectrum ι μ)

theorem log_ten (h : 10000 ≤ H) (m : onset H ≤ M) : 10 ≤ log (scale M) := by
  have g : (10000:ℝ) ≤ H := by exact_mod_cast h
  linarith [log_room h m,one_le_pow₀ (show (1:ℝ) ≤ H by linarith) (n := 10)]

theorem high_frequency {L : ℝ} (a : 10 ≤ L) (prime : Bool)
    (d : Fintype.card ι ≤ H) (z : β) :
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    ‖D.pruned A (selector prime) L⁻¹ z - D.principal A L⁻¹ z‖ ≤
      2*C*L^(-(3/8):ℝ)*(L^(16*H)*momentWeight A z) := by
  intro C
  have b := D.multiplier_floor a d
  have u : 0 < L := by linarith
  have c : 0 ≤ C := (by positivity : 0 ≤ L⁻¹^(2*H)).trans b
  obtain ⟨r,t⟩ := high_room a D.dim_pos b
  have g := (D.full_bound A d (selector_le prime) (by linarith : 3 ≤ L) z).trans r
  have e := g.trans (le_mul_of_one_le_right (by change 0 ≤ C*_*_;positivity) (moment_ge A z))
  have f : ‖D.principal A L⁻¹ z‖ ≤ C * momentWeight A z := by
    rw [principal,norm_mul,Complex.norm_of_nonneg c]
    exact mul_le_mul_of_nonneg_left (kernel_weight A z) c
  have y := f.trans (le_mul_of_one_le_right
    (mul_nonneg c (zero_le_one.trans (moment_ge A z))) t)
  apply (norm_sub_le _ _).trans
  unfold C at *
  linarith only [e,y]
end
end Explicit.Design
