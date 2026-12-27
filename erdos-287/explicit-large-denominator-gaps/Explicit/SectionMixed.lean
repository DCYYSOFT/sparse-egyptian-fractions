import Explicit.SectionPacket
namespace Explicit
open Geometry Finset LargeGaps MeasureTheory Filter
noncomputable section
variable {k H d : ℕ} {β : Type*} [MeasurableSpace β] {μ : Measure β}
variable (T : Transform (Label k) μ) (e : Order k H d)

theorem integrated_packet (r : Fin (H-d) → ℝ) (z : β) :
    (∫ s, sectionPacket T e r z s ∂orthant (Fin d)) =
      T.g z * (∏ i, Complex.exp (-T.x z (e (.inl i))*r i)) /
        ∏ j, T.x z (e (.inr j)) := by
  simp_rw [packet_split]
  rw [integral_const_mul,orthant,integral_fintype_prod_eq_prod (E := fun _ : Fin d => ℝ)
      (fun j x => Complex.exp (-T.x z (e (.inr j))*x))]
  have g (j : Fin d) : (∫ x in Set.Ioi (0:ℝ), Complex.exp (-T.x z (e (.inr j))*x)) =
      (T.x z (e (.inr j)))⁻¹ := by
    rw [integral_exp_mul_complex_Ioi (by rw [Complex.neg_re,T.hx];norm_num :
      (-T.x z (e (.inr j))).re < 0)]
    simp
  simp_rw [g]
  rw [prod_inv_distrib,div_eq_mul_inv]

theorem mixed_section [SigmaFinite μ] (r : Fin (H-d) → ℝ) :
    (sectionTransform (divided T) e).mixed r =
      (-1:ℂ)^(H-d) * ∫ s, T.inverse (join e r s) ∂orthant (Fin d) := by
  have h := integral_integral_swap (sectionPacket_int T e r)
  change _ = _ * ∫ s, ∫ z, sectionPacket T e r z s ∂μ ∂orthant (Fin d)
  rw [← h,← integral_const_mul,Transform.mixed]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sectionTransform,divided,laplace,prod_mul_distrib,prod_neg,card_univ,
    Fintype.card_fin,integrated_packet]
  rw [← e.prod_comp (T.x z),Fintype.prod_sum_type]
  have g : ∏ i, T.x z (e (.inl i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    norm_pos_iff.mp (zero_lt_one.trans_le ((T.hx z _).symm.le.trans (Complex.re_le_norm _)))
  have b : ∏ i, T.x z (e (.inr i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    norm_pos_iff.mp (zero_lt_one.trans_le ((T.hx z _).symm.le.trans (Complex.re_le_norm _)))
  field_simp [g,b]
end
end Explicit
