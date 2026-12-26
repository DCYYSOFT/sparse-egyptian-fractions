import LargeGaps.SignalBound
namespace LargeGaps
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] {μ : Measure β} {w : ℕ}

def finiteMean (prime : Bool) (S : Finset (Above w)) (H : (ι → ℕ) → (ι → ℕ) → ℂ) :=
  ∑ f : S → Pick ι, (denom prime (jointMod (underlying S) f):ℂ)⁻¹ *
    H (side (underlying S) f false) (side (underlying S) f true)

theorem selector_le (prime : Bool) : |selector prime| ≤ 1 := by cases prime <;> simp [selector]

namespace Spectrum
variable (A : Spectrum ι μ)

def inversePair (t : ℝ) (r s : ι → ℕ) := ∫ z, A.integrand r s t z ∂μ

theorem finite_integral (prime : Bool) {t : ℝ} (ht : 0 < t) (S : Finset (Above w)) :
    (∫ z, A.g z * A.partialProduct (selector prime) t S z ∂μ) =
      finiteMean prime S (A.inversePair t) := by
  let c := fun f : S → Pick ι => (denom prime (jointMod (underlying S) f):ℂ)⁻¹
  let I := fun f : S → Pick ι =>
    A.integrand (side (underlying S) f false) (side (underlying S) f true) t
  have h (z : β) : A.g z * A.partialProduct (selector prime) t S z =
      ∑ f, c f * I f z := by
    rw [partialProduct,finite_euler,mul_sum]
    apply sum_congr rfl
    intro f _
    unfold c I integrand
    ring
  simp_rw [h]
  rw [integral_finsetSum univ (f := fun f z => c f * I f z)
    (fun f _ => (A.integrable_sides S f ht).const_mul (c f))]
  simp only [integral_const_mul,finiteMean,inversePair,c,I]

theorem finite_convergence (w : ℕ) (prime : Bool) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : Finset (Above w) => finiteMean prime S (A.inversePair t))
      atTop (𝓝 ((t:ℂ)^(univ : Finset ι).card * A.mainTerm w (selector prime) t)) := by
  simp_rw [← A.finite_integral prime ht]
  exact A.integrated_raw w (selector_le prime) ht
end Spectrum
end
end LargeGaps
