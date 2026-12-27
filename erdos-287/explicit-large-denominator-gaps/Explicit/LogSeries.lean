import Explicit.WaveChange
namespace Explicit.Local
open LargeGaps Finset Real
noncomputable section

def logTail (n : ℕ) := (2+log ((n:ℝ)+1))/((n:ℝ)+1)
def logTerm (n : ℕ) := log n/(n:ℝ)^2

theorem log_step {x : ℝ} (p : 1 ≤ x) :
    log (x+1)/(x+1)^2 ≤ (2+log x)/x - (2+log (x+1))/(x+1) := by
  have a : 0 < x := by linarith
  have t := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) a.ne',le_sub_iff_add_le,le_div_iff₀ a] at t
  have b : log (x+1) ≤ log x+1 := by
    by_contra! m
    nlinarith
  refine le_trans (div_le_div_of_nonneg_left (log_nonneg (by linarith : 1 ≤ x+1))
    (by positivity : 0 < x*(x+1)) (by nlinarith : x*(x+1) ≤ (x+1)^2)) ?_
  field_simp
  linarith

theorem log_sum (n : ℕ) : ∑ i ∈ range n, logTerm i ≤ 3 := by
  rcases n with _ | _ | n
  · simp
  · norm_num [logTerm]
  rw [sum_range_succ',sum_range_succ']
  simp only [logTerm,Nat.cast_zero,Real.log_zero,zero_div,add_zero,Nat.cast_add_one,
    zero_add,log_one]
  have a := sum_le_sum (s := range n) (fun i _ =>
    log_step (show 1 ≤ (i:ℝ)+1 by simp))
  have e := sum_range_sub' logTail n
  simp only [logTail,Nat.cast_add_one] at e
  rw [e] at a
  change _ ≤ logTail 0 - logTail n at a
  have b : 0 ≤ logTail n := by
    have t := log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
    unfold logTail; positivity
  refine a.trans ?_
  have c : logTail 0 = 2 := by simp [logTail]
  linarith

theorem log_series : Summable logTerm ∧ ∑' n, logTerm n ≤ 3 := by
  have a (n) : 0 ≤ logTerm n := div_nonneg (log_natCast_nonneg _) (sq_nonneg _)
  exact ⟨summable_of_sum_range_le a log_sum,tsum_le_of_sum_range_le a log_sum⟩
end
end Explicit.Local
