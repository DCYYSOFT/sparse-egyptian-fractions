import Explicit.ExtrasDensity
import Explicit.SectionMixed
namespace Explicit.Design
open Geometry Finset LargeGaps MeasureTheory Filter Real
noncomputable section
variable {k H d p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H d)

theorem restrict_box {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (R : ℝ)
    (h : ∀ x i, R ≤ x i → f x = 0) :
    (∫ x, f x ∂orthant ι) =
      ∫ x, f x ∂Measure.pi fun _ : ι => MeasureTheory.volume.restrict (Set.Ioc 0 R) := by
  let U := Set.univ.pi (fun _ : ι => Set.Iic R)
  have g : ∀ x ∉ U, f x = 0 := by
    intro x m
    have t : ¬∀ i, x i ≤ R := fun v => m (fun i _ => v i)
    obtain ⟨i,u⟩ := not_forall.mp t
    exact h x i (le_of_not_ge u)
  have u : (orthant ι).restrict U =
      Measure.pi fun _ : ι => MeasureTheory.volume.restrict (Set.Ioc 0 R) := by
    rw [orthant,Measure.restrict_pi_pi]
    congr 1
    funext i
    rw [Measure.restrict_restrict measurableSet_Iic,Set.Iic_inter_Ioi]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero g,u]

def sectionDensity (r : Fin (H-d) → ℝ) :=
  ∫ s, D.density l (join e r s) ∂orthant (Fin d)

theorem section_formula (r : Fin (H-d) → ℝ) :
    D.sectionDensity l e r =
      (∏ i, (D.slice l).g (r i)) * ((D.slice l).A^d *
        D.cut.marginal ((D.slice l).extras (Fin d)) r) := by
  have v (s : Fin d → ℝ) (j) (h : unitLength H * cutoff H ≤ s j) :
      D.density l (join e r s) = 0 :=
    D.density_box l _ (e (.inr j)) (by rwa [join_right])
  rw [sectionDensity,restrict_box _ _ v,SoftCut.marginal,Slice.extra_expectation,
    Fintype.card_fin,mul_div_cancel₀ _ (pow_ne_zero _ (D.slice l).a_pos.ne'),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [density,← e.prod_comp (fun i => (D.slice l).g (join e r s i)),Fintype.prod_sum_type]
  simp only [join_left,join_right]
  rw [← Slice.total,join_total,mul_assoc]

def sectionCore (d : ℕ) :=
  (D.slice l).A^(2*d) * ((D.slice l).D^(H-d) * (D.slice l).retainedPart D.cut d)
end
end Explicit.Design
