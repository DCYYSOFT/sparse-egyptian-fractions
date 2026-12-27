import Explicit.ControlMap
import Explicit.ReciprocalPrime
namespace Explicit.Mark.ShortChoice
open Real Finset Products
noncomputable section
variable (w : ShortChoice) {N q F : ℕ}
def markSet (N : ℕ) := if w.square ∨ w.j.val < 5 then ({1} : Finset ℕ) else
  (Ioc ⌊exp (lower w.j * log N)⌋₊ ⌊exp (upper w.j * log N)⌋₊).filter Nat.Prime

theorem mark_mem (t : 0 < log N) (g : ¬(w.square ∨ w.j.val < 5)) :
    q ∈ w.markSet N ↔ q.Prime ∧ lower w.j < coord N q ∧ coord N q ≤ upper w.j := by
  rw [markSet,ite_eq_right g,mem_filter]
  by_cases a : q.Prime
  · have b : 0 < (q:ℝ) := by exact_mod_cast a.pos
    simp only [mem_Ioc,a,and_true,true_and,Nat.floor_lt (exp_pos _).le,
      Nat.le_floor_iff (exp_pos _).le,coord,lt_div_iff₀ t,div_le_iff₀ t,
      lt_log_iff_exp_lt b,log_le_iff_le_exp b]
  simp [a]

theorem factor_sum (t : 0 < log N) (h : 0 < F) (X : ℝ) :
    w.factor N F * X = ∑ q ∈ w.markSet N, if q ∣ F then X else 0 := by
  by_cases g : w.square ∨ w.j.val < 5
  · rw [markSet,ite_eq_left g,sum_singleton,ite_eq_left (one_dvd _)]
    rcases g with a|a
    · simp [factor,a]
    simp [factor,marks,a]
  have f : (w.markSet N).filter (· ∣ F) =
      F.primeFactors.filter (fun q => lower w.j < coord N q ∧ coord N q ≤ upper w.j) := by
    ext q
    simp only [mem_filter,w.mark_mem t g,Nat.mem_primeFactors,h.ne',ne_eq,not_false_eq_true]
    tauto
  rw [← sum_filter,f,sum_const,nsmul_eq_mul,factor,ite_eq_right (not_or.mp g).1,
    marks,ite_eq_right (not_or.mp g).2,count]
end
end Explicit.Mark.ShortChoice
