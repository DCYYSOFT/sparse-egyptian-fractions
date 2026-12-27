import Explicit.Transform
namespace Explicit
open Finset AddChar ZMod
open scoped ComplexConjugate
noncomputable section
def G : ℝ := 26/7
def marker (S : Finset Vertex) (x : Vertex) := if x ∈ S then G else 0
def deficit (S : Finset Vertex) : ℝ := 1-(S.card:ℝ)/7

theorem marker_hat (S : Finset Vertex) (j : Freq) :
    hat (marker S) j = (∑ x ∈ S, phase x j) / 7 := by
  simp only [hat,marker,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,G,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem marker_zero (S : Finset Vertex) :
    hat (marker S) 0 = ((1-deficit S:ℝ):ℂ) := by
  rw [marker_hat]
  simp [phase,deficit]

theorem marker_sq (S : Finset Vertex) : dot (marker S) (marker S) = G*(1-deficit S) := by
  unfold dot marker
  simp only [ite_mul,zero_mul,ite_true,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [G,deficit]
  <;> ring

theorem phase_shift (x z : Vertex) (j : Freq) : phase (x-z) j = phase x j * phase (-z) j := by
  simp only [phase,sub_eq_add_neg,map_add,add_mul,map_add_eq_mul]

theorem phase_unit (x : Vertex) (j : Freq) : ‖phase x j‖ = 1 := by
  rw [phase,ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem full_size {S : Finset Vertex} (a : independent S) (n : S.card = 7) (j : Freq) :
    ‖hat (marker S) j‖ = ‖hat (marker startSet) j‖ := by
  obtain ⟨z,hz⟩ := block_of_seven a n.ge
  rw [marker_hat,marker_hat,← hz,sum_image sub_left_injective.injOn]
  simp_rw [phase_shift]
  rw [← sum_mul,norm_div,norm_div,norm_mul,phase_unit,mul_one]
end
end Explicit
