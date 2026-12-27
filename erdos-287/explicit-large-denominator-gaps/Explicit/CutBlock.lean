import Explicit.BlockSquare
namespace Explicit.SieveBound
open LargeGaps Finset
noncomputable section
variable (S T : Finset ℕ) (z y : ℕ → ℂ) (f : ℕ → ℕ) (x : PrimitiveChar)

def cut := ∑ m ∈ S, z m * x.val m * block (T.filter fun n => n ≤ f m) y x

theorem cut_base (a : ℕ) (l : ∀ n ∈ T, a < n) (r : ∀ n ∈ T, n ≤ a+1) :
    cut S T z y f x = block (S.filter fun m => a+1 ≤ f m) z x * block T y x := by
  unfold cut
  rw [block,sum_mul,sum_filter]
  apply sum_congr rfl
  intro m _
  split
  · rename_i h
    rw [filter_true_of_mem (fun n t => (r n t).trans h)]
  · rename_i h
    have e : T.filter (fun n => n ≤ f m) = ∅ := filter_eq_empty_iff.mpr fun n t =>
      fun g => h (le_trans (l n t) g)
    simp [e,block]

theorem cut_split (b : ℕ) :
    cut S T z y f x =
      cut (S.filter fun m => ¬b ≤ f m) (T.filter fun n => n ≤ b) z y f x +
      cut (S.filter fun m => b ≤ f m) (T.filter fun n => ¬n ≤ b) z y f x +
      block (S.filter fun m => b ≤ f m) z x * block (T.filter fun n => n ≤ b) y x := by
  unfold cut block
  rw [sum_mul]
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  by_cases v : b ≤ f m
  · simp only [v,not_true_eq_false,ite_false,ite_true,zero_add,← mul_add,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> first | ring1 | omega
  · simp only [v,not_false_eq_true,ite_true,ite_false,add_zero]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> first | ring1 | omega
end
end Explicit.SieveBound
