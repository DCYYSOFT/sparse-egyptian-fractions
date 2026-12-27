import Explicit.MarkSupport
namespace Explicit.Lattice.Rays
open Finset Mark
noncomputable section
variable {i k : Entry} {m n j : ℕ}

def diagonal (i k : Entry) : ℝ := if i = k then 1 else 0
def weighted (m : ℕ) (i : Entry) (f : ℕ → ℝ) := ∑ n ∈ band m i, f n/n

theorem count_step (q : Fine m) (a : 5 ≤ i.val) (b : 5 ≤ k.val) (p : n ∈ band m i) :
    prepend n (counted m k (rawFour i k j m)) =
      fun d y => diagonal i k*rawFour i k j m d y+counted m k (rawFour i k j m) d y := by
  funext d y
  change tally (markWeight m k) (d+1) (Fin.cons n y)*prepend n (rawFour i k j m) d y = _
  rw [tally_cons,different_band q a b p,skip_four q a b a p,add_mul]
  rfl

theorem count_remaining (q : Fine m) (a : 5 ≤ i.val) (b : 5 ≤ k.val) (p : n ∈ band m i) :
    m*expect (m-n) (prepend n (counted m k (rawFour i k j m))) =
      diagonal i k*singleMass i k j m (m-n) +
      weighted m k (fun l => singleMass i k j m (m-n-l)) := by
  have z := band_small q a p
  have t : symmetric (rawFour i k j m) := symm_fourth _ _ _ _
  rw [count_step q a b p,expect_add,expect_mul,select_band q b (by omega) t,mul_add,
    mul_left_comm (m:ℝ),mul_sum,weighted]
  refine congrArg (_ + ·) (sum_congr rfl fun l u => ?_)
  rw [skip_four q a b b u,← mul_div_assoc]
  rfl

theorem double_select (q : Fine m) (a : 5 ≤ i.val) (b : 5 ≤ k.val) (j : ℕ) :
    mean i k j m = weighted m i (fun n => diagonal i k*singleMass i k j m (m-n) +
      weighted m k (fun l => singleMass i k j m (m-n-l))) := by
  have h : joint i k j m = counted m i (counted m k (rawFour i k j m)) := by
    funext d y
    rw [joint_eq,mark_tally a,mark_tally b];rfl
  have t : symmetric (rawFour i k j m) := symm_fourth _ _ _ _
  rw [mean,h,select_band q a (by omega) (symm_counted _ _ t),mul_sum,weighted]
  exact sum_congr rfl fun n u => by rw [← mul_div_assoc,count_remaining q a b u]
end
end Explicit.Lattice.Rays
