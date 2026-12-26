import LargeGaps.ProbeSplit
namespace LargeGaps
open Finset MeasureTheory
open scoped SchwartzMap
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N X U : ℕ} {I : Finset PrimitiveChar} {A B : ℝ}

theorem waveL1_nonneg (ψ : 𝓢(ℝ,ℂ)) : 0 ≤ waveL1 ψ :=
  integral_nonneg fun _ => norm_nonneg _

def meanProbe (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) (I : Finset PrimitiveChar) (a : ArithmeticFunction ℝ) :=
  ∑ x ∈ I, ‖probe ψ N X a x‖

theorem mean_convolution (a b : ArithmeticFunction ℝ) (h : closedWindow ψ N X)
    (le : U ≤ X) (cut : ∀ n ∈ Ioc U X, a n = 0) (ap : 0 ≤ A) (bp : 0 ≤ B)
    (ha : BlockControl I X (afVal a) A) (hb : BlockControl I X (afVal b) B) :
    meanProbe ψ N X I (a*b) ≤ ((Nat.log 2 U:ℝ)+1)*(waveL1 ψ*(A*B*(2*X))) := by
  unfold meanProbe
  simp_rw [probe_split a b _ h le cut]
  apply (sum_le_sum (fun x _ => norm_sum_le _ _)).trans
  rw [sum_comm]
  let Z := waveL1 ψ*(A*B*(2*X))
  have e (j : ℕ) (_ : j ∈ range (Nat.log 2 U+1)) :
      (∑ x ∈ I, ‖bilinearBlock ψ N (piece (Ioc 0 U) j) (Ioc 0 (X/2^j))
        (afVal a) (afVal b) x‖) ≤ Z := by
    let Y := min U (2*2^j)
    have sub : piece (Ioc 0 U) j ⊆ Ioc 0 Y := by
      intro m hm
      obtain ⟨p,u⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      have k := (piece_inside (s := Ioc 0 U) (fun i hi => (mem_Ioc.mp hi).1) j m hm).2
      exact mem_Ioc.mpr ⟨p,le_min u k.le⟩
    have f := ha Y ((min_le_left _ _).trans le) _ sub
    have g := hb (X/2^j) (Nat.div_le_self _ _) _ (Subset.refl _)
    apply (block_mean ψ N _ _ _ _ I (fun _ m => (mem_Ioc.mp (sub m)).1)
      (fun _ m => (mem_Ioc.mp m).1) (by positivity) (by positivity) f g).trans
    apply mul_le_mul_of_nonneg_left _ (waveL1_nonneg _)
    have d : (Y:ℝ)*(X/2^j:ℕ) ≤ 2*X := by
      have t : Y*(X/2^j) ≤ 2*X := (Nat.mul_le_mul_right (X/2^j) (show Y ≤ 2*2^j from min_le_right _ _)).trans
        (by rw [mul_assoc,mul_comm (2^j)]; exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self X (2^j)))
      exact_mod_cast t
    convert mul_le_mul_of_nonneg_left d (mul_nonneg ap bp) using 1
    ring
  apply (sum_le_sum e).trans
  simp [Z]
end
end LargeGaps
