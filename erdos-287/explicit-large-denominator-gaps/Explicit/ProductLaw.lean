import Explicit.SliceMean
namespace Explicit.Slice
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {l r : ℝ} (s : Slice l r)
def joint (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => s.law)
instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (s.joint ι) := by unfold joint; infer_instance
variable {ι : Type*} [Fintype ι]
def total (x : ι → ℝ) := ∑ i, x i

theorem total_mem : MemLp total 2 (s.joint ι) := by
  exact memLp_finsetSum (f := fun i (x : ι → ℝ) => x i) univ
    (fun i _ => s.id_mem.comp_measurePreserving (measurePreserving_eval (fun _ : ι => s.law) i))

theorem sum_mean :
    (∫ x, total x ∂s.joint ι) = (Fintype.card ι : ℝ)*s.mean := by
  have t (i : ι) : Integrable (fun x : ι → ℝ => x i) (s.joint ι) :=
    (s.id_mem.comp_measurePreserving (measurePreserving_eval (fun _ : ι => s.law) i)).integrable (by norm_num)
  have e (i : ι) : (∫ x : ι → ℝ, x i ∂s.joint ι) = s.mean :=
    integral_comp_eval (μ := fun _ : ι => s.law) (i := i) s.id_mem.aestronglyMeasurable
  unfold total
  rw [integral_finsetSum _ (fun i _ => t i)]
  simp only [e,sum_const,card_univ,nsmul_eq_mul]

theorem sum_variance :
    variance total (s.joint ι) = (Fintype.card ι:ℝ)*variance id s.law := by
  have t := variance_sum_pi (μ := fun _ : ι => s.law) (X := fun _ => id) (fun _ => s.id_mem)
  have e : (∑ i : ι, fun x : ι → ℝ => id (x i)) = total := by
    funext x
    simp only [Finset.sum_apply,id_eq,total]
  rw [e,sum_const,card_univ,nsmul_eq_mul] at t
  exact t
end
end Explicit.Slice
