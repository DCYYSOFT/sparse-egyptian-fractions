import Explicit.CutCost
namespace Explicit.SieveBound
open LargeGaps Finset
noncomputable section
variable {R A B : ℕ} {I : Finset PrimitiveChar}

def sharpBlock (S T : Finset ℕ) (z y : ℕ → ℂ) (l u : ℕ) (x : PrimitiveChar) :=
  ∑ m ∈ S, ∑ n ∈ T with l < m*n ∧ m*n ≤ u, z m * y n * x.val (m*n)

theorem sharp_eq (S T : Finset ℕ) (z y : ℕ → ℂ) {l u : ℕ} (v : l ≤ u)
    (a : ∀ m ∈ S, 0 < m) (x : PrimitiveChar) :
    sharpBlock S T z y l u x =
      cut S T z y (fun m => u/m) x - cut S T z y (fun m => l/m) x := by
  unfold sharpBlock cut block
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m t => ?_
  simp only [mul_sum,sum_filter,← sum_sub_distrib,Nat.le_div_iff_mul_le (a m t),
    mul_comm _ m,x.mult]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> first | ring1 | omega

theorem sharp_cost (p : 0 < R) (u : ∀ x ∈ I, x.q ≤ R)
    (z y : ℕ → ℂ) (S T : Finset ℕ) {l r : ℕ} (v : l ≤ r)
    (a : ∀ m ∈ S, 0 < m ∧ m ≤ A) (b : ∀ n ∈ T, 0 < n ∧ n ≤ B) :
    ∑ x ∈ I, ‖sharpBlock S T z y l r x‖ ≤
      2*((Nat.log 2 B:ℝ)+2)*(cost R A * cost R B) * (size S z * size T y) := by
  have w (i : ℕ) := cut_cost p u z y (fun m => i/m) (Nat.log 2 B+1) S T
    (fun m t => (a m t).2) (fun n t => (b n t).2) 0 (fun n t => (b n t).1)
    (fun n t => by rw [zero_add];exact (b n t).2.trans (Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) B).le)
  simp only [sharp_eq S T z y v (fun m t => (a m t).1)]
  refine (sum_le_sum (fun x (_ : x ∈ I) => norm_sub_le _ _)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (w r) (w l)).trans_eq ?_
  push_cast
  ring
end
end Explicit.SieveBound
