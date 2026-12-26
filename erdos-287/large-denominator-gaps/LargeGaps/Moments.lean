import LargeGaps.Base
namespace LargeGaps
open Finset
variable {ι : Type*}

def mean (s : Finset ι) (w f : ι → ℝ) : ℝ := ∑ i ∈ s, w i * f i

/-- Finite form of the group probability estimate, with a free error radius. -/
theorem group_bound (s : Finset ι) (w X Y Z : ι → ℝ) (D t : ℝ)
    (pos : 0 < t) (hw : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1)
    (hit : ∀ i ∈ s, X i ≤ Z i * Y i)
    (ind : ∀ i ∈ s, (Z i)^2 ≤ 1)
    (variance : mean s w (fun i => (Y i - D)^2) ≤ t^2) :
    mean s w X ≤ D * mean s w Z + t := by
  have h : ∑ i ∈ s, 2*t*(w i * X i) ≤
      ∑ i ∈ s, (2*t*D*(w i * Z i) + w i * (Y i - D)^2 + t^2*w i) := by
    apply sum_le_sum
    intro i hi
    have u := mul_le_mul_of_nonneg_left (hit i hi) (show 0 ≤ 2*t by positivity)
    have v := mul_le_mul_of_nonneg_left (ind i hi) (sq_nonneg t)
    have a : 2*t*X i ≤ 2*t*D*Z i + (Y i - D)^2 + t^2 := by
      nlinarith [sq_nonneg (Y i-D-t*Z i)]
    convert mul_le_mul_of_nonneg_left a (hw i hi) using 1 <;> ring
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,one] at h
  unfold mean at *
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  linarith

theorem mass_bound (s : Finset ι) (w U : ι → ℝ) (m g κ b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1)
    (top : ∀ i ∈ s, U i ≤ g) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (atom : ∀ i ∈ s, w i ≤ b) (ex : m + κ ≤ mean s w U) :
    κ ≤ ((s.filter fun i => m < U i).card : ℝ) * (g*b) := by
  classical
  have h : mean s w U ≤ ∑ i ∈ s, (m * w i + if m < U i then g*b else 0) := by
    apply sum_le_sum
    intro i hi
    split
    · have a := mul_le_mul_of_nonneg_left (top i hi) (hw i hi)
      nlinarith [mul_le_mul_of_nonneg_left (atom i hi) hg, mul_nonneg hm (hw i hi)]
    · rename_i z
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_of_not_gt z) (hw i hi)
  rw [sum_add_distrib,← mul_sum,one,← sum_filter,sum_const,nsmul_eq_mul] at h
  linarith
end LargeGaps
