import Explicit.WindowBound
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
theorem decay_combined (f : 𝓢(ℝ, ℂ)) (k : ℕ) (hk : k+1 ≤ 12) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)+(K+K) ∧ 0 < C ∧ ∀ b : ℝ, |(-2*Real.pi)*b| ≤ 1 →
      ∀ x : ℝ, DifferentiableAt ℝ (kernel f b) x ∧
      (1+|x|)^k * (‖kernel f b x‖ + |x| *‖deriv (kernel f b) x‖) ≤ C := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.kernel_decay f (k+1) hk w
  refine ⟨C+C,by rw [eqC],by positivity,fun b hb x => ?_⟩
  obtain ⟨d,e,u⟩ := h b hb x
  refine ⟨d,?_⟩
  rw [mul_add,← mul_assoc _ |x|]
  apply add_le_add _ _
  · apply le_trans _ e
    gcongr
    · simp
    · omega
  · apply le_trans _ u
    rw [pow_succ]
    gcongr
    linarith
theorem mult_differences (f : 𝓢(ℝ, ℂ)) (k : ℕ) (hk : k+1 ≤ 12) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)+(K+K) ∧ 0 < C ∧ ∀ b : ℝ, |(-2*Real.pi)*b| ≤ 1 →
    ∀ p l W T J : ℝ, 0 < J → 0 < W → 0 ≤ T →
    (∀ y ∈ Set.Icc J (2*J), |p/y| ≤ W ∧ T ≤ |l/y|) →
    ‖mult (kernel f b) p l J‖ ≤ W*(C/(1+T)^k) ∧
    ∀ z : ℝ, J ≤ z → z+1 ≤ 2*J →
      ‖mult (kernel f b) p l (z+1) - mult (kernel f b) p l z‖ ≤ W*(C/(1+T)^k)/J := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.decay_combined f k hk w
  refine ⟨C,by rw [eqC],hc,fun b hb p l W T J jp wp tp win => ?_⟩
  let G := kernel f b
  let F := mult G p l
  have aux (y : ℝ) (hy : y ∈ Set.Icc J (2*J)) :
      DifferentiableAt ℝ F y ∧ ‖F y‖ ≤ W*(C/(1+T)^k) ∧
      ‖deriv F y‖ ≤ W*(C/(1+T)^k)/J := by
    obtain ⟨a,r⟩ := win y hy
    obtain ⟨d,e⟩ := h b hb (l/y)
    obtain ⟨g,u⟩ := mult_deriv G p l y (jp.trans_le hy.1) d
    have s : ‖G (l/y)‖ + |l/y| * ‖deriv G (l/y)‖ ≤ C/(1+T)^k := by
      rw [le_div_iff₀' (by positivity)]
      apply le_trans _ e
      gcongr
    refine ⟨g,?_,?_⟩
    · unfold F mult
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul a ((le_add_of_nonneg_right (by positivity)).trans s)
        (norm_nonneg _) wp.le
    · rw [le_div_iff₀' jp]
      apply (mul_le_mul_of_nonneg_right hy.1 (norm_nonneg _)).trans
      exact u.trans (mul_le_mul a s (by positivity) wp.le)
  refine ⟨(aux J ⟨le_rfl,by linarith⟩).2.1,fun z hz hz' => ?_⟩
  have v := (convex_Icc J (2*J)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (aux x hx).1) (fun x hx => (aux x hx).2.2)
    (show z ∈ Set.Icc J (2*J) from ⟨hz,by linarith⟩)
    (show z+1 ∈ Set.Icc J (2*J) from ⟨by linarith,hz'⟩)
  rw [add_sub_cancel_left,norm_one,mul_one] at v
  exact v
end
end LargeGaps.Effective
