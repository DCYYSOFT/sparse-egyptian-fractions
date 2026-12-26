import LargeGaps.Orthogonal
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] {J : ℕ}

def binWidth (j : Fin J) : ℝ := 2^j.val
def binTotal (J : ℕ) : ℝ := ∑ j : Fin J, (binWidth j)⁻¹
def boxMass (f : ι → Fin J) : ℝ := ∏ i, (binWidth (f i))⁻¹
def boxWidth (f : ι → Fin J) : ℝ := ∑ i, binWidth (f i)

theorem bin_pos (j : Fin J) : 0 < binWidth j := by unfold binWidth; positivity
theorem mass_pos (f : ι → Fin J) : 0 < boxMass f :=
  prod_pos fun _i _ => inv_pos.mpr (bin_pos _)

theorem total_one (hJ : 0 < J) : 1 ≤ binTotal J := by
  have h := single_le_sum (f := fun j : Fin J => (binWidth j)⁻¹)
    (fun j _ => (inv_pos.mpr (bin_pos j)).le) (mem_univ (⟨0,hJ⟩ : Fin J))
  simpa [binWidth,binTotal] using h

theorem total_mass (ι : Type*) [Fintype ι] [DecidableEq ι] (J : ℕ) :
    ∑ f : ι → Fin J, boxMass f = (binTotal J)^(Fintype.card ι) := by
  classical
  have h := Fintype.prod_sum (fun (_ : ι) (j : Fin J) => (binWidth j)⁻¹)
  simpa only [boxMass,binTotal,prod_const,card_univ] using h.symm

theorem coordinate_mass [DecidableEq ι] (J : ℕ) (i : ι) :
    (∑ f : ι → Fin J, boxMass f * binWidth (f i)) * binTotal J =
      J * (binTotal J)^(Fintype.card ι) := by
  classical
  let w := fun k : ι => fun j : Fin J => (binWidth j)⁻¹ *
    (if k = i then binWidth j else 1)
  have h : ∀ f : ι → Fin J, boxMass f * binWidth (f i) = ∏ k, w k (f k) := by
    intro f
    unfold w boxMass
    rw [prod_mul_distrib]
    simp
  have eq (k : ι) : ∑ j, w k j = if k = i then (J:ℝ) else binTotal J := by
    by_cases e : k = i
    · simp [w,e,inv_mul_cancel₀ (bin_pos _).ne']
    · simp [w,e,binTotal]
  simp_rw [h,← Fintype.prod_sum w,eq]
  rw [← card_univ,← prod_const]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun _ => binTotal J) (mem_univ i)]
  have u : ∏ k ∈ univ.erase i, (if k = i then (J:ℝ) else binTotal J) =
      ∏ _k ∈ univ.erase i, binTotal J :=
    prod_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1
  rw [u,ite_eq_left rfl]
  ring

theorem width_mass (ι : Type*) [Fintype ι] [DecidableEq ι] (J : ℕ) :
    (∑ f : ι → Fin J, boxMass f * boxWidth f) * binTotal J =
      Fintype.card ι * (J:ℝ) * (binTotal J)^(Fintype.card ι) := by
  simp only [boxWidth,mul_sum]
  rw [sum_comm,sum_mul]
  simp_rw [coordinate_mass]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
end
end LargeGaps
