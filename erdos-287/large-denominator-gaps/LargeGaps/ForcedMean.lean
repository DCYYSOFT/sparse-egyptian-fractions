import LargeGaps.ForcedEuler
namespace LargeGaps
open Filter Function Finset MeasureTheory
open scoped Classical
noncomputable section
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] {μ : Measure β}
variable {w : ℕ} {P S T : Finset (Above w)}

def forcedMean (g : P → Pick ι) (S : Finset (Above w)) (H : (ι → ℕ) → (ι → ℕ) → ℂ) :=
  ∑ f : S → Pick ι, (if agrees g f then (denom true (jointMod (underlying S) f):ℂ)⁻¹ else 0) *
    H (side (underlying S) f false) (side (underlying S) f true)

theorem stable_forced {B : ℕ} (h : S ⊆ T) (hs : Covers S B) (hp : P ⊆ S)
    (g : P → Pick ι) {H : (ι → ℕ) → (ι → ℕ) → ℂ} (hb : BoundedPair H B) :
    forcedMean g S H = forcedMean g T H := by
  let j : S → T := fun p => ⟨p.val,h p.property⟩
  have hj : Injective j := fun _ _ a => Subtype.ext (congrArg (fun p : T => p.val) a)
  apply Fintype.sum_of_injective (pad j) (pad_inj hj)
  · intro f hf
    by_contra hn
    have b := hb _ _ (right_ne_zero_of_mul hn)
    apply hf
    apply pad_range hj
    intro p m
    by_contra u
    obtain ⟨d,i,le⟩ := used_side (underlying_prime T) (underlying_inj T) f p u
    have l : underlying T p ≤ B := le.trans (by cases d; exact (b i).1; exact (b i).2)
    exact m ⟨⟨p.val,hs p.val l⟩,rfl⟩
  · intro f
    have a : agrees g (pad j f) ↔ agrees g f := by
      constructor
      · intro m p l
        rw [← pad_on hj f p]
        exact m (j p) l
      · intro m p l
        exact (pad_on hj f ⟨p.val,hp l⟩).trans (m _ l)
    rw [a,← pad_joint hj,← pad_side hj (underlying_inj T),← pad_side hj (underlying_inj T)]
    rfl

namespace Spectrum
variable (A : Spectrum ι μ)

theorem forced_integral (g : P → Pick ι) {t : ℝ} (ht : 0 < t) (S : Finset (Above w)) :
    (∫ z, A.g z * ∏ p ∈ S, forcedRaw g (A.x z) (A.y z) t p ∂μ) =
      forcedMean g S (A.inversePair t) := by
  let c := fun f : S → Pick ι => if agrees g f then (denom true (jointMod (underlying S) f):ℂ)⁻¹ else 0
  let I := fun f : S → Pick ι =>
    A.integrand (side (underlying S) f false) (side (underlying S) f true) t
  have h (z : β) : A.g z * (∏ p ∈ S, forcedRaw g (A.x z) (A.y z) t p) =
      ∑ f, c f * I f z := by
    rw [forced_euler,mul_sum]
    apply sum_congr rfl
    intro f _
    unfold c I integrand
    split_ifs <;> ring
  simp_rw [h]
  rw [integral_finsetSum univ (f := fun f z => c f * I f z)
    (fun f _ => (A.integrable_sides S f ht).const_mul (c f))]
  simp only [integral_const_mul,forcedMean,inversePair,c,I]
end Spectrum
end
end LargeGaps
