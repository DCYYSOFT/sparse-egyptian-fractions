import LargeGaps.SquareFormula
import LargeGaps.SupportBound
namespace LargeGaps.Transform
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ) [SigmaFinite μ]

theorem bounded_square {s t : ℝ} (hf : upperSupport T.inverse s) (ht : 0 < t) :
    BoundedPair (T.square.inversePair t) ⌈Real.exp (s/t)⌉₊ := by
  intro r q h i
  rw [square_pair,coefficient,coefficient] at h
  exact ⟨log_bound hf ht r (right_ne_zero_of_mul (left_ne_zero_of_mul h)) i,
    log_bound hf ht q (right_ne_zero_of_mul (right_ne_zero_of_mul h)) i⟩

theorem selector_product {w d : ℕ} (hd : d+1 ≤ w) (prime : Bool) :
    Multipliable (density (w := w) d (selector prime)) := by
  cases prime with
  | false => exact (density_product (Nat.le_of_succ_le hd)).1
  | true =>
    have eq : density (w := w) d 1 = density (d+1) 0 := funext (same_density d)
    change Multipliable (density (w := w) d 1)
    rw [eq]
    exact (density_product hd).1

variable [DecidableEq ι]

theorem coefficient_limit {w : ℕ} (hw : (univ : Finset ι).card+1 ≤ w) (prime : Bool)
    {s : ℝ} (hf : upperSupport T.inverse s) (S : ℝ → Finset (Above w))
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Covers (S t) ⌈Real.exp (s/t)⌉₊) :
    Tendsto (fun t : ℝ => finiteMean prime (S t)
      (fun r q => T.coefficient t r * T.coefficient t q) / (t:ℂ)^(univ : Finset ι).card)
      (𝓝[>] (0:ℝ)) (𝓝 ((ratio w (univ : Finset ι).card (selector prime):ℂ)*
        ∫ r, T.mixed r ^ 2 ∂orthant ι)) := by
  have eq (t : ℝ) : (fun r q => T.coefficient t r * T.coefficient t q) =
      T.square.inversePair t := funext (fun r => funext (fun q => (T.square_pair t r q).symm))
  simp_rw [eq,← T.square_energy]
  apply T.square.limit_mean prime (selector_product hw prime)
  filter_upwards [hs,self_mem_nhdsWithin] with t h ht
  exact ⟨_,h,T.bounded_square hf ht⟩
end
end LargeGaps.Transform
