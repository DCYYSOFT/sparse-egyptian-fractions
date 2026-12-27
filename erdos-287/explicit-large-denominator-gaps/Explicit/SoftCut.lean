import Explicit.Concentration
namespace Explicit
open MeasureTheory Finset
noncomputable section
structure SoftCut where
  f : ℝ → ℝ
  meas : Measurable f
  bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  flat : ∀ x, x ≤ 0.9999*delta → f x = 1
  vanish : ∀ x, delta ≤ x → f x = 0

namespace SoftCut
variable (C : SoftCut) {ι ρ : Type*} [Fintype ι] [Fintype ρ]
open Slice
def marginal (ν : Measure (ρ → ℝ)) (x : ι → ℝ) :=
  ∫ y, C.f (total x + total y) ∂ν

theorem total_meas : Measurable (total : (ι → ℝ) → ℝ) := by
  unfold total
  fun_prop

variable (ν : Measure (ρ → ℝ)) [IsProbabilityMeasure ν]
theorem marginal_meas : Measurable (C.marginal ν : (ι → ℝ) → ℝ) := by
  have m : Measurable (fun z : (ι → ℝ) × (ρ → ℝ) => C.f (total z.1 + total z.2)) :=
    C.meas.comp ((total_meas.comp measurable_fst).add (total_meas.comp measurable_snd))
  exact (m.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem marginal_bounds (x : ι → ℝ) : 0 ≤ C.marginal ν x ∧ C.marginal ν x ≤ 1 := by
  constructor
  · exact integral_nonneg fun y => (C.bounds _).1
  · unfold marginal
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (1:ℝ)) ?_).trans (by simp)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (C.bounds _).1]
    exact (C.bounds _).2

theorem marginal_flat (a : ∀ᵐ y ∂ν, total y ≤ 0.0001*delta)
    {x : ι → ℝ} (h : total x ≤ 0.9998*delta) : C.marginal ν x = 1 := by
  have e : (fun y => C.f (total x+total y)) =ᵐ[ν] (fun _ => (1:ℝ)) :=
    a.mono fun y t => C.flat _ (by linarith)
  exact (integral_congr_ae e).trans (by simp)

theorem marginal_int (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] :
    Integrable (fun x : ι → ℝ => (C.marginal ν x)^2) μ := by
  apply (integrable_const (1:ℝ)).mono' ((C.marginal_meas ν).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  obtain ⟨a,b⟩ := C.marginal_bounds ν x
  nlinarith
end SoftCut
end
end Explicit
