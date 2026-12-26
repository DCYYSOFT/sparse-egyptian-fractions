import LargeGaps.LocalLimit
import LargeGaps.Infinite
namespace LargeGaps
open Filter
open scoped Topology
noncomputable section
variable {ι α : Type*} {w : ℕ}

abbrev Above (w : ℕ) := {p : ℕ // p.Prime ∧ w < p}

def tailBound (d : ℕ) (p : Above w) : ℝ := 192^d * (1/(p.val:ℝ))^2

theorem tail_summable (w d : ℕ) : Summable (tailBound (w := w) d) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : (1:ℕ)<2)).subtype
    (fun p : ℕ => p.Prime ∧ w < p)
  unfold tailBound
  simpa only [Function.comp_apply,div_pow,one_pow] using h.mul_left (192^d:ℝ)

theorem above_half (p : Above w) : 1/(p.val:ℝ) ≤ 1/2 := by
  have h : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.property.1.two_le
  gcongr

def factor (s : Finset ι) (e : ℝ) (x y : Above w → ι → ℂ) (p : Above w) :=
  correction s e (1/p.val) (x p) (y p)

theorem factor_bound (s : Finset ι) {e : ℝ} (he : |e| ≤ 1)
    (x y : Above w → ι → ℂ) (hx : ∀ p, ∀ i ∈ s, ‖x p i‖ ≤ 1)
    (hy : ∀ p, ∀ i ∈ s, ‖y p i‖ ≤ 1) :
    Multipliable (factor s e x y) ∧
    ‖∏' p, factor s e x y p‖ ≤ Real.exp (∑' p : Above w, tailBound s.card p) :=
  bounded_product _ (tail_summable w s.card) fun p =>
    correction_error s (by positivity) (above_half p) he _ _ (hx p) (hy p)

theorem factor_limit {l : Filter α} (s : Finset ι) {e : ℝ} (he : |e| ≤ 1)
    (x y : α → Above w → ι → ℂ)
    (hx : ∀ p, ∀ i ∈ s, Tendsto (fun n => x n p i) l (𝓝 1))
    (hy : ∀ p, ∀ i ∈ s, Tendsto (fun n => y n p i) l (𝓝 1))
    (bound : ∀ᶠ n in l, ∀ p, ∀ i ∈ s, ‖x n p i‖ ≤ 1 ∧ ‖y n p i‖ ≤ 1) :
    Tendsto (fun n => ∏' p, factor s e (x n) (y n) p) l
      (𝓝 (∏' p : Above w, factor s e (fun _ _ => 1) (fun _ _ => 1) p)) := by
  apply dominated_product (tail_summable w s.card)
  · exact fun p => correction_limit s (by positivity) (above_half p) he
      (fun n => x n p) (fun n => y n p) (hx p) (hy p)
  · filter_upwards [bound] with n h p
    exact correction_error s (by positivity) (above_half p) he (x n p) (y n p)
      (fun i hi => (h p i hi).1) (fun i hi => (h p i hi).2)
end
end LargeGaps
