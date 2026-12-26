import LargeGaps.Integrated
namespace LargeGaps
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {α β : Type*} [MeasurableSpace β] {μ : Measure β} {l : Filter α}

theorem uniform_integral [l.NeBot] [l.IsCountablyGenerated]
    {f : α → β → ℂ} {g : β → ℂ} {M B : β → ℝ}
    (fm : ∀ᶠ t in l, Measurable (f t)) (gm : Measurable g)
    (lim : ∀ z, Tendsto (fun t => f t z) l (𝓝 (g z)))
    (bd : ∀ᶠ t in l, ∀ z, ‖f t z‖ ≤ B z)
    (mm : Measurable M) (mp : ∀ z, 0 ≤ M z)
    (int : Integrable (fun z => M z * B z) μ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in l, ∀ (v : β → ℂ) (c : ℝ), 0 ≤ c → AEStronglyMeasurable v μ →
      (∀ z, ‖v z‖ ≤ c*M z) →
      ‖(∫ z, v z * f t z ∂μ) - ∫ z, v z * g z ∂μ‖ ≤ c*η := by
  have bg (z : β) : ‖g z‖ ≤ B z :=
    le_of_tendsto (lim z).norm (bd.mono fun _ h => h z)
  have u : Tendsto (fun t => ∫ z, M z * ‖f t z - g z‖ ∂μ) l (𝓝 0) := by
    rw [← integral_zero β ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 2*(M z * B z))
    · filter_upwards [fm] with t ht
      exact (mm.mul (ht.sub gm).norm).aestronglyMeasurable
    · filter_upwards [bd] with t ht
      apply Eventually.of_forall
      intro z
      rw [Real.norm_of_nonneg (mul_nonneg (mp z) (norm_nonneg _)),mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (mp z)
      exact (norm_sub_le _ _).trans (by linarith [ht z,bg z])
    · exact int.const_mul 2
    · apply Eventually.of_forall
      intro z
      simpa using ((lim z).sub_const (g z)).norm.const_mul (M z)
  filter_upwards [fm,bd,u.eventually (gt_mem_nhds he)] with t ht bt et v c cp vm hv
  have aux (a : β → ℂ) (am : Measurable a) (ba : ∀ z, ‖a z‖ ≤ B z) :
      Integrable (fun z => v z * a z) μ := by
    apply (int.const_mul c).mono' (vm.mul am.aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    change ‖v z * a z‖ ≤ c * (M z * B z)
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul (hv z) (ba z) (norm_nonneg _) (mul_nonneg cp (mp z))
  have j : Integrable (fun z => M z * ‖f t z - g z‖) μ := by
    apply (int.const_mul 2).mono' (mm.mul (ht.sub gm).norm).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    change ‖M z * ‖f t z - g z‖‖ ≤ 2*(M z * B z)
    rw [Real.norm_of_nonneg (mul_nonneg (mp z) (norm_nonneg _)),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (mp z)
    exact (norm_sub_le _ _).trans (by linarith [bt z,bg z])
  rw [← integral_sub (aux _ ht bt) (aux _ gm bg)]
  apply le_trans _ (mul_le_mul_of_nonneg_left et.le cp)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (j.const_mul c)
  apply Eventually.of_forall
  intro z
  rw [← mul_sub,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv z) (norm_nonneg _)
end
end LargeGaps
