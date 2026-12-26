import LargeGaps.Pole
import LargeGaps.ZetaBound
namespace LargeGaps
open Filter
open scoped Topology

theorem pole_near :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < ε → 1/2 ≤ ‖z*riemannZeta (1+z)‖ := by
  have h := riemannZeta_residue_one.norm.eventually
    (lt_mem_nhds (show (1:ℝ)/2 < ‖(1:ℂ)‖ by norm_num))
  obtain ⟨ε,hp,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨ε,hp,fun z hz u => ?_⟩
  have hit : 1+z ∈ Metric.ball (1:ℂ) ε ∩ ({1} : Set ℂ)ᶜ := by
    simp [Metric.mem_ball,dist_eq_norm,u,hz]
  have bound : 1/2 < ‖(1+z-1)*riemannZeta (1+z)‖ := he hit
  simpa using bound.le

theorem pole_far :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, 1 ≤ z.re →
      ‖pole z t‖ ≤ 2 ∧ ‖(pole z t)⁻¹‖*t^2 ≤ 2 := by
  have h := (pole_limit (z := 1) one_ne_zero).norm.eventually
    (gt_mem_nhds (show ‖(1:ℂ)⁻¹‖ < 2 by norm_num))
  filter_upwards [self_mem_nhdsWithin,h] with t ht h₁ z hz
  have tp : 0 < t := ht
  have shift : 1+t ≤ (shifted z t).re := by
    simp only [shifted,Complex.add_re,Complex.one_re,Complex.re_ofReal_mul]
    gcongr
    exact le_mul_of_one_le_right tp.le hz
  obtain ⟨a,b⟩ := zeta_bound (show 1 < 1+t by linarith) shift
  have cap : t * ‖riemannZeta ((1+t:ℝ):ℂ)‖ ≤ 2 := by
    change ‖pole 1 t‖ < 2 at h₁
    simpa [pole,shifted,norm_mul,abs_of_pos tp] using h₁.le
  constructor
  · rw [pole,norm_mul,Complex.norm_of_nonneg tp.le]
    exact (mul_le_mul_of_nonneg_left a tp.le).trans cap
  · rw [pole,mul_inv,norm_mul,norm_inv,Complex.norm_of_nonneg tp.le]
    rw [show t⁻¹*‖(riemannZeta (shifted z t))⁻¹‖*t^2 =
      t*‖(riemannZeta (shifted z t))⁻¹‖ by field_simp]
    exact (mul_le_mul_of_nonneg_left b tp.le).trans cap
end LargeGaps
