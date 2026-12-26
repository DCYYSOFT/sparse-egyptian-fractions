import LargeGaps.Combination
import LargeGaps.CoefficientLimit
namespace LargeGaps
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
variable {ι κ : Type*} [Fintype ι] {w : ℕ}

def tensorSum (U : Finset κ) (f : κ → ι → SmoothLine) (r : ι → ℝ) :=
  ∑ a ∈ U, ∏ i, (f a i).f (r i)

def mixedSum (U : Finset κ) (f : κ → ι → SmoothLine) (r : ι → ℝ) :=
  ∑ a ∈ U, ∏ i, deriv (f a i).f (r i)

def realCoeff (F : (ι → ℝ) → ℝ) (t : ℝ) (r : ι → ℕ) :=
  (∏ i, (ArithmeticFunction.moebius (r i):ℝ)) * F (fun i => t*Real.log (r i))

theorem combo_coeff (U : Finset κ) (f : κ → ι → SmoothLine) (t : ℝ) (r : ι → ℕ) :
    (combination U f).coefficient t r = (realCoeff (tensorSum U f) t r:ℂ) := by
  rw [Transform.coefficient,combination_value,realCoeff,tensorSum]
  push_cast
  rfl

theorem combo_energy (U : Finset κ) (f : κ → ι → SmoothLine) :
    (∫ r, (combination U f).mixed r ^ 2 ∂orthant ι) =
      ((∫ r, mixedSum U f r ^ 2 ∂orthant ι : ℝ):ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with r
  rw [combination_mixed,mixedSum]
  push_cast
  rfl

variable [DecidableEq ι]

def signedMean (prime : Bool) (S : Finset (Above w)) (F : (ι → ℝ) → ℝ) (t : ℝ) :=
  ∑ a : S → Pick ι, (denom prime (jointMod (underlying S) a):ℝ)⁻¹ *
    (realCoeff F t (side (underlying S) a false) * realCoeff F t (side (underlying S) a true))

theorem combo_mean (prime : Bool) (S : Finset (Above w)) (U : Finset κ)
    (f : κ → ι → SmoothLine) (t : ℝ) :
    finiteMean prime S (fun r q => (combination U f).coefficient t r *
      (combination U f).coefficient t q) = (signedMean prime S (tensorSum U f) t:ℂ) := by
  unfold finiteMean signedMean
  simp_rw [combo_coeff]
  push_cast
  rfl

theorem signed_limit (hw : (univ : Finset ι).card+1 ≤ w) (prime : Bool) (U : Finset κ)
    (f : κ → ι → SmoothLine) {s : ℝ}
    (hf : ∀ r, (∀ i, 0 ≤ r i) → tensorSum U f r ≠ 0 → ∀ i, r i ≤ s)
    (S : ℝ → Finset (Above w))
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Covers (S t) ⌈Real.exp (s/t)⌉₊) :
    Tendsto (fun t => signedMean prime (S t) (tensorSum U f) t / t^(univ : Finset ι).card)
      (𝓝[>] (0:ℝ)) (𝓝 (ratio w (univ : Finset ι).card (selector prime) *
        ∫ r, mixedSum U f r ^ 2 ∂orthant ι)) := by
  have h : upperSupport (combination U f).inverse s := by
    intro r hr hn
    apply hf r hr
    intro e
    apply hn
    rw [combination_value]
    simpa only [tensorSum,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_zero] using
      congrArg Complex.ofReal e
  have a := (combination U f).coefficient_limit hw prime h S hs
  simp_rw [combo_mean,combo_energy,← Complex.ofReal_pow,← Complex.ofReal_div,
    ← Complex.ofReal_mul] at a
  exact Complex.continuous_re.continuousAt.tendsto.comp a
end
end LargeGaps
