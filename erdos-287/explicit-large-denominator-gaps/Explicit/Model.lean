import Explicit.Pointwise
namespace Explicit.Mark
open Real
noncomputable section
def main (i : Entry) : ℝ :=
  if i.val < 5 then 1/s i else log (upper i/lower i)/s i
def yMain := 0.9991/(0.271437:ℝ)+0.0009/0.225014750

theorem y_bound : |yMain| ≤ 5 ∧ yMain ≤ 3.684780999998 := by
  unfold yMain
  norm_num

theorem arithmetic : ∀ i : Entry, (i.val < 5 → 10^9 ≤ 5*first i) ∧
    (5 ≤ i.val → hi i*10^9 ≤ lo i*10^9 + 5*first i*lo i) := by decide +kernel

theorem main_bound (i : Entry) : |main i| ≤ 5 := by
  have p : 0 < s i := eps_pos.trans_le ((supported i).1.le.trans (supported i).2.1)
  unfold main
  split
  next h =>
    have r : (10:ℝ)^9 ≤ 5*first i := by exact_mod_cast (arithmetic i).1 h
    rw [abs_of_pos (by positivity),div_le_iff₀ p,s]
    linarith
  next h =>
    have u := (intervals i).2.2.2.2 (by omega)
    have a : (0:ℝ) < lo i := by exact_mod_cast (show 0 < lo i by omega)
    have b : (lo i:ℝ) ≤ hi i := by exact_mod_cast u.2.1.le
    have e : (hi i:ℝ)*10^9 ≤ lo i*10^9 + 5*first i*lo i := by
      exact_mod_cast (arithmetic i).2 (by omega)
    have c : 0 < lower i := by unfold lower;positivity
    have d : 1 ≤ upper i/lower i :=
      (one_le_div c).mpr (by unfold lower upper;linarith)
    rw [abs_of_nonneg (div_nonneg (log_nonneg d) p.le),div_le_iff₀ p]
    refine (log_le_sub_one_of_pos (zero_lt_one.trans_le d)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ c,lower,upper,s]
    linarith
end
end Explicit.Mark
