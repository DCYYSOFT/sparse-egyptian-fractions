import LargeGaps.LogScale
import LargeGaps.ShelfEnergy
namespace LargeGaps
open Finset MeasureTheory
noncomputable section
variable {ι κ : Type*} [Fintype ι]

theorem sum_sq_disjoint (s : Finset κ) (z : κ → ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → z a * z b = 0) :
    (∑ a ∈ s, z a)^2 = ∑ a ∈ s, z a ^ 2 := by
  classical
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum,sum_eq_single_of_mem a ha,sq]
  intro b hb ne
  exact h a ha b hb ne.symm

theorem orthogonal_energy (S : Finset κ) (f : κ → ι → SmoothLine)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ i, ∀ x, deriv (f a i).f x * deriv (f b i).f x = 0) :
    (∫ r, mixedSum S f r ^ 2 ∂orthant ι) =
      ∑ a ∈ S, ∏ i, lineEnergy (f a i) := by
  have eq (r : ι → ℝ) : mixedSum S f r ^ 2 =
      ∑ a ∈ S, ∏ i, deriv (f a i).f (r i) ^ 2 := by
    unfold mixedSum
    simp_rw [prod_pow]
    apply sum_sq_disjoint
    intro a ha b hb ne
    obtain ⟨i,hi⟩ := h a ha b hb ne
    rw [← prod_mul_distrib]
    exact prod_eq_zero (mem_univ i) (hi _)
  simp_rw [eq]
  unfold orthant
  rw [integral_finsetSum S]
  · apply sum_congr rfl
    intro a _
    exact integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (μ := fun _ => volume.restrict (Set.Ioi (0:ℝ))) (fun i x => deriv (f a i).f x ^ 2)
  · intro a _
    exact Integrable.fintype_prod (μ := fun _ => volume.restrict (Set.Ioi (0:ℝ)))
      (f := fun i x => deriv (f a i).f x ^ 2) (fun i => energy_integrable _)

theorem shelf_disjoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 2*a ≤ b ∨ 2*b ≤ a)
    (x : ℝ) : deriv (shelf ha).f x * deriv (shelf hb).f x = 0 := by
  by_contra hn
  obtain ⟨la,ua⟩ := shelf_deriv_region ha (left_ne_zero_of_mul hn)
  obtain ⟨lb,ub⟩ := shelf_deriv_region hb (right_ne_zero_of_mul hn)
  rcases h with h|h <;> linarith

def dyadicLine {a : ℝ} (ha : 0 < a) (j : ℕ) :=
  shelf (show 0 < a*2^j by positivity)

theorem dyadic_separated {a : ℝ} (ha : 0 < a) {j k : ℕ} (h : j ≠ k)
    (x : ℝ) : deriv (dyadicLine ha j).f x * deriv (dyadicLine ha k).f x = 0 := by
  have aux {m n : ℕ} (e : m < n) : 2*(a*2^m) ≤ a*2^n := by
    rw [show 2*(a*2^m) = a*2^(m+1) by ring]
    gcongr
    · norm_num
    · omega
  apply shelf_disjoint
  exact (lt_or_gt_of_ne h).imp aux aux
end
end LargeGaps
