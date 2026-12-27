import Explicit.SectionCore
namespace Explicit.Design
open Geometry Finset LargeGaps MeasureTheory Filter Real
noncomputable section
variable {k H d p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H d)

theorem marginal_square (s : Slice (unitLength H) (cutoff H)) (C : SoftCut) (d : ℕ) :
    (∫ r : Fin (H-d) → ℝ, ((∏ i, s.g (r i))*(s.A^d*C.marginal (s.extras (Fin d)) r))^2
      ∂Measure.pi fun _ => Slice.line (unitLength H) (cutoff H)) =
      s.A^(2*d)*(s.D^(H-d)*s.retainedPart C d) := by
  rw [Slice.retainedPart,Slice.joint_expectation,Fintype.card_fin,
    mul_div_cancel₀ _ (pow_ne_zero _ s.d_pos.ne'),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  ring

theorem section_energy :
    (∫ r, D.sectionDensity l e r ^ 2 ∂orthant (Fin (H-d))) = D.sectionCore l d := by
  have z (r : Fin (H-d) → ℝ) (i) (h : unitLength H*cutoff H ≤ r i) :
      D.sectionDensity l e r ^ 2 = 0 := by
    have v (s : Fin d → ℝ) : D.density l (join e r s) = 0 :=
      D.density_box l _ (e (.inl i)) (by rwa [join_left])
    simp [sectionDensity,v]
  rw [restrict_box _ _ z]
  simp_rw [D.section_formula l e]
  exact marginal_square (D.slice l) D.cut d

theorem orthant_nn (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂orthant ι, ∀ i, 0 ≤ x i := by
  rw [orthant,← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with x hx
  exact fun i => (show 0 < x i from hx i (Set.mem_univ i)).le

variable {β : Type*} [MeasurableSpace β] {μ : Measure β} [SigmaFinite μ]
theorem section_mixed_energy (T : Transform (Label k) μ)
    (hf : ∀ r, (∀ i, 0 ≤ r i) → T.inverse r = (D.density l r:ℂ)) :
    (∫ r, (sectionTransform (divided T) e).mixed r ^ 2 ∂orthant (Fin (H-d))) =
      (D.sectionCore l d:ℂ) := by
  rw [← D.section_energy l e,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [orthant_nn (Fin (H-d))] with r h
  rw [mixed_section,mul_pow,← pow_mul,mul_comm (H-d) 2,pow_mul,
    Complex.ofReal_pow,sectionDensity,← integral_complex_ofReal]
  norm_num
  congr 1
  apply integral_congr_ae
  filter_upwards [orthant_nn (Fin d)] with s t
  apply hf
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => rw [join_left];exact h j
  | inr j => rw [join_right];exact t j
end
end Explicit.Design
