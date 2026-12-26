import LargeGaps.PoleControl
namespace LargeGaps
open Filter
open scoped Topology

theorem inv_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, 1 ≤ z.re →
      ‖(pole z t)⁻¹‖ ≤ C*‖z‖^2 := by
  obtain ⟨ε,ep,e⟩ := pole_near
  refine ⟨max 2 (2/ε^2),by positivity,?_⟩
  filter_upwards [pole_far,self_mem_nhdsWithin] with t far ht z hz
  have tp : 0 < t := ht
  have one := hz.trans (Complex.re_le_norm z)
  have zp : 0 < ‖z‖ := by linarith
  by_cases small : t*‖z‖ < ε
  · have u := e (t*z) (mul_ne_zero (Complex.ofReal_ne_zero.mpr tp.ne') (norm_pos_iff.mp zp))
      (by rw [norm_mul,Complex.norm_of_nonneg tp.le]; exact small)
    have fact : (t:ℂ)*z*riemannZeta (1+t*z) = z*pole z t := by
      unfold pole shifted
      ring
    rw [fact,norm_mul] at u
    have pp : 0 < ‖pole z t‖ := pos_of_mul_pos_right (by linarith : 0 < ‖z‖*‖pole z t‖) zp.le
    rw [norm_inv]
    apply le_trans _ (show 2*‖z‖ ≤ max 2 (2/ε^2)*‖z‖^2 by
      gcongr
      · exact le_max_left .. 
      · exact le_self_pow₀ one (by decide))
    rw [inv_le_iff_one_le_mul₀ pp]
    nlinarith
  · have r := pow_le_pow_left₀ ep.le (le_of_not_gt small) 2
    rw [mul_pow] at r
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 2 (2/ε^2)) (sq_nonneg ‖z‖))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (far z hz).2 (sq_nonneg _)

theorem pair_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y : ℂ, 1 ≤ x.re → 1 ≤ y.re →
      ‖zetaPair x y t‖ ≤ C*‖x‖^2*‖y‖^2 := by
  obtain ⟨C,hc,h⟩ := inv_majorant
  refine ⟨2*C*C,by positivity,?_⟩
  filter_upwards [pole_far,h] with t p a x y hx hy
  have b := (p (x+y) (by rw [Complex.add_re]; linarith)).1
  rw [zetaPair,div_eq_mul_inv,mul_inv,norm_mul,norm_mul]
  apply le_trans (mul_le_mul b (mul_le_mul (a x hx) (a y hy) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity))
  exact le_of_eq (by ring)
end LargeGaps
