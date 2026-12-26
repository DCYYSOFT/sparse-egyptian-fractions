import LargeGaps.Moments
namespace LargeGaps
open Finset
variable {ι α : Type*}

theorem mean_sum (s : Finset ι) (w : ι → ℝ) (T : Finset α) (f : α → ι → ℝ) :
    mean s w (fun n => ∑ i ∈ T, f i n) = ∑ i ∈ T, mean s w (f i) := by
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]

theorem sum_lower (s : Finset ι) (w : ι → ℝ) (T : Finset α) (f : α → ι → ℝ)
    (L : ℝ) (low : ∀ i ∈ T, L ≤ mean s w (f i)) :
    T.card * L ≤ mean s w (fun n => ∑ i ∈ T, f i n) := by
  rw [mean_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum low

theorem second_bound (s : Finset ι) (w : ι → ℝ) (T : Finset α) (f : α → ι → ℝ)
    (A B : ℝ) (hB : 0 ≤ B)
    (diag : ∀ i ∈ T, mean s w (fun n => f i n ^ 2) ≤ A)
    (off : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → mean s w (fun n => f i n * f j n) ≤ B) :
    mean s w (fun n => (∑ i ∈ T, f i n)^2) ≤ T.card * A + (T.card : ℝ)^2 * B := by
  classical
  have eq (n) : (∑ i ∈ T, f i n)^2 = ∑ i ∈ T, ∑ j ∈ T, f i n * f j n := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [eq]
  rw [mean_sum s w T (fun i n => ∑ j ∈ T, f i n * f j n)]
  calc
    _ ≤ ∑ _i ∈ T, (A + T.card * B) := by
      apply sum_le_sum
      intro i hi
      rw [mean_sum s w T (fun j n => f i n * f j n)]
      calc
        _ ≤ ∑ j ∈ T, ((if i = j then A else 0) + B) := by
          apply sum_le_sum
          intro j hj
          by_cases e : i = j
          · subst j
            simp only [ite_true,← sq]
            exact (diag i hi).trans (le_add_of_nonneg_right hB)
          · simpa [e] using off i hi j hj e
        _ = _ := by rw [sum_add_distrib]; simp [hi]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem variance_bound (s : Finset ι) (w : ι → ℝ) (T : Finset α) (f : α → ι → ℝ)
    (D L A B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B) (one : ∑ i ∈ s, w i = 1)
    (low : ∀ i ∈ T, L ≤ mean s w (f i))
    (diag : ∀ i ∈ T, mean s w (fun n => f i n ^ 2) ≤ A)
    (off : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → mean s w (fun n => f i n * f j n) ≤ B) :
    mean s w (fun n => ((∑ i ∈ T, f i n)-D)^2) ≤
      T.card * A + (T.card : ℝ)^2 * B - 2*D*(T.card * L) + D^2 := by
  let Y (n : ι) := ∑ i ∈ T, f i n
  have eq : mean s w (fun n => (Y n-D)^2) =
      mean s w (fun n => Y n^2) - 2*D*mean s w Y + D^2 := by
    unfold mean
    conv_rhs => rhs; rw [← one_mul (D^2),← one]
    rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  rw [eq]
  exact add_le_add_left (sub_le_sub (second_bound s w T f A B hB diag off)
    (mul_le_mul_of_nonneg_left (sum_lower s w T f L low) (by positivity))) _
end LargeGaps
