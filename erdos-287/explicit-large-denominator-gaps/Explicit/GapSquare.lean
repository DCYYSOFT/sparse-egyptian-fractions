import Explicit.Indicator
namespace Explicit
open Finset
open scoped ComplexConjugate
noncomputable section

def volume (X : Vertex → ℝ) := (∑ x, X x) / 26

theorem norm_gap (z w : ℂ) : ‖z-w‖^2 = ‖z‖^2 - 2*corr z w + ‖w‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,corr,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem norm_cancel {X : Vertex → ℝ} {S : Finset Vertex} (hx : ∀ x ∉ S, X x = 0) :
    ∑ j, ‖hat X j - hat (marker S) j‖^2 =
      dot X X - 2*G*volume X + G*(1-deficit S) := by
  simp_rw [norm_gap]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,parseval,hat_energy,hat_energy,marker_sq]
  have e : dot X (marker S) = G * volume X := by
    unfold dot volume
    rw [← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases m : x ∈ S
    · simp [marker,m,mul_comm]
    · simp [hx x m]
  rw [e]
  ring

theorem dot_mono {X Y : Vertex → ℝ} (h : ∀ x, 0 ≤ X x ∧ X x ≤ Y x) : dot X X ≤ dot X Y := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (h x).2 (h x).1)) (by norm_num)
end
end Explicit
