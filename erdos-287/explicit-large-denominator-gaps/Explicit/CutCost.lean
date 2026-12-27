import Explicit.CutBlock
namespace Explicit.SieveBound
open LargeGaps Finset
noncomputable section
variable {R A B : ℕ} {I : Finset PrimitiveChar}

theorem cut_cost (p : 0 < R) (u : ∀ x ∈ I, x.q ≤ R)
    (z y : ℕ → ℂ) (f : ℕ → ℕ) (k : ℕ) (S T : Finset ℕ)
    (a : ∀ m ∈ S, m ≤ A) (b : ∀ n ∈ T, n ≤ B) (d : ℕ)
    (l : ∀ n ∈ T, d < n) (r : ∀ n ∈ T, n ≤ d+2^k) :
    ∑ x ∈ I, ‖cut S T z y f x‖ ≤
      ((k:ℝ)+1)*(cost R A * cost R B) * (size S z * size T y) := by
  have c := mul_nonneg (cost_nn R A) (cost_nn R B)
  induction k generalizing S T d with
  | zero =>
    simp only [cut_base S T z y f _ d l r,Nat.cast_zero,zero_add,one_mul]
    refine (plain p u _ _ _ _ (fun m t => a m (mem_filter.mp t).1) b).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (size_mono z (filter_subset _ _)) (size_nn _ _)) c
  | succ k ih =>
    let j := d+2^k
    let P := fun m => j ≤ f m
    let Q := fun n => n ≤ j
    have aa (m) (t : m ∈ S.filter P) := a m (mem_filter.mp t).1
    have bb (n) (t : n ∈ T.filter Q) := b n (mem_filter.mp t).1
    have t₁ := ih (S.filter fun m => ¬P m) (T.filter Q)
      (fun m t => a m (mem_filter.mp t).1) bb d
      (fun n t => l n (mem_filter.mp t).1) (fun n t => (mem_filter.mp t).2)
    have t₂ := ih (S.filter P) (T.filter fun n => ¬Q n)
      aa (fun n t => b n (mem_filter.mp t).1) j
      (fun n t => lt_of_not_ge (mem_filter.mp t).2)
      (fun n t => by have w := r n (mem_filter.mp t).1;rw [pow_succ] at w;unfold j;omega)
    have t₃ := (plain p u _ _ z y aa bb).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (size_mono z (filter_subset _ _)) (size_mono y (filter_subset _ _))
        (size_nn _ _) (size_nn _ _)) c)
    have w := add_le_add t₁ t₂
    rw [← mul_add] at w
    have v := split_size S T z y (fun m => ¬P m) Q
    simp only [not_not] at v
    have e := add_le_add (w.trans (mul_le_mul_of_nonneg_left v
      (mul_nonneg (by positivity) c))) t₃
    simp only [cut_split S T z y f _ j]
    refine (sum_le_sum (fun x (_ : x ∈ I) => (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl))).trans ?_
    rw [sum_add_distrib,sum_add_distrib]
    refine e.trans_eq ?_
    push_cast
    ring
end
end Explicit.SieveBound
