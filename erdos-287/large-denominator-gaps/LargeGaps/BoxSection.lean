import LargeGaps.BoxEnergy
namespace LargeGaps
open Finset MeasureTheory
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ} {a : ℝ}

def completions (κ : Type*) [Fintype κ] [DecidableEq κ] (T : ℝ) (p : ι → Fin J) :=
  boxes κ J (T-boxWidth p)

def projected (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : ℕ) (T : ℝ) := (univ : Finset (ι → Fin J)).sigma (completions κ T)

def sectionLine (ha : 0 < a) (p : Σ _ : ι → Fin J, κ → Fin J) := boxLine ha p.1

omit [DecidableEq ι] in
theorem box_integrable (ha : 0 < a) (p : ι → Fin J) :
    Integrable (fun r => ∏ i, deriv (boxLine ha p i).f (r i) ^ 2) (orthant ι) :=
  Integrable.fintype_prod (μ := fun _ => volume.restrict (Set.Ioi (0:ℝ)))
    (f := fun i x => deriv (boxLine ha p i).f x ^ 2) (fun i => energy_integrable (boxLine ha p i))

variable [Fintype κ] [DecidableEq κ]

theorem section_square (ha : 0 < a) (J : ℕ) (T : ℝ) (r : ι → ℝ) :
    mixedSum (projected ι κ J T) (sectionLine ha) r ^ 2 =
      ∑ p : ι → Fin J, ((completions κ T p).card:ℝ)^2 *
        ∏ i, deriv (boxLine ha p i).f (r i) ^ 2 := by
  unfold mixedSum projected
  rw [sum_sigma]
  simp only [sectionLine,sum_const,nsmul_eq_mul,prod_pow,← mul_pow]
  apply sum_sq_disjoint
  intro p _ q _ ne
  obtain ⟨i,h⟩ := distinct_box ha ne
  rw [mul_mul_mul_comm,← prod_mul_distrib,prod_eq_zero (mem_univ i) (h _),mul_zero]

theorem section_energy (ha : 0 < a) (J : ℕ) (T : ℝ) :
    (∫ r, mixedSum (projected ι κ J T) (sectionLine ha) r ^ 2 ∂orthant ι) =
      (baseEnergy/a)^Fintype.card ι *
        ∑ p : ι → Fin J, ((completions κ T p).card:ℝ)^2 * boxMass p := by
  simp_rw [section_square]
  rw [integral_finsetSum univ (fun p _ => (box_integrable ha p).const_mul _),mul_sum]
  apply sum_congr rfl
  intro p _
  rw [integral_const_mul,mul_left_comm,← box_factor ha p]
  congr 1
  exact integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
    (μ := fun _ => volume.restrict (Set.Ioi (0:ℝ))) (fun i x => deriv (boxLine ha p i).f x ^ 2)
end
end LargeGaps
