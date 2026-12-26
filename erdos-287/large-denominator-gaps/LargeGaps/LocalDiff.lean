import LargeGaps.Local
namespace LargeGaps

theorem local_diff {e t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) (he : |e| ≤ 1)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖localZ t x y - 1 - localU e t x y‖ ≤ 14*t^2 := by
  have ep : ‖(e:ℂ)‖ ≤ 1 := by simpa using he
  obtain ⟨u,_,nz⟩ := local_den a b ep
  have eq : localU e t x y - t*linear x y =
      (t:ℂ)^2*e*linear x y/(1-t*(e:ℂ)) := by
    unfold localU
    rw [mul_comm (e:ℂ),eq_div_iff nz,sub_mul,div_mul_cancel₀ _ nz]
    ring
  have le : ‖localU e t x y - t*linear x y‖ ≤ 6*t^2 := by
    rw [eq,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg a,
      div_le_iff₀ (norm_pos_iff.mpr nz)]
    apply le_trans (mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) ep) (lin_norm hx hy)
      (norm_nonneg _) (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg t)]
  rw [← sub_sub_sub_cancel_right (localZ t x y - 1) (localU e t x y) (t*linear x y)]
  apply (norm_sub_le _ _).trans
  linarith [(local_z_bounds a b hx hy).2.2]
end LargeGaps
