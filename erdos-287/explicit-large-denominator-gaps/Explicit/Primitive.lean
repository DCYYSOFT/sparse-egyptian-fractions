import Explicit.AntiStep
namespace Explicit.Lattice.Rays
open Finset
noncomputable section

def cubic (t : ℤ) : ℝ := if t < 0 then 0 else if t%2 = 0 then
  (t:ℝ)*(t+2)*(t+4)/24 else ((t:ℝ)+1)*(t+2)*(t+3)/24
def stairs (t : ℤ) : ℝ :=
  if t < 0 then 0 else if t%2 = 0 then 1+(t:ℝ)/2 else 0

theorem positive_primitive : primitive positive cubic := by
  intro t
  unfold back positive
  by_cases e : t < 0
  · simp only [cubic,ite_eq_left e,ite_eq_left (by omega : t-2 < 0),
      ite_eq_left (by omega : t-2-2 < 0),show t.toNat = 0 by omega]
    norm_num
  by_cases h : t < 4
  · have p : 0 ≤ t := by omega
    interval_cases t <;> norm_num [cubic]
  have v : ((t.toNat:ℕ):ℝ) = (t:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ t)
  simp only [cubic,ite_eq_right e,ite_eq_right (by omega : ¬t-2 < 0),
    ite_eq_right (by omega : ¬t-2-2 < 0),show (t-2)%2 = t%2 by omega,
    show (t-2-2)%2 = t%2 by omega,v,Int.cast_sub,Int.cast_ofNat]
  split <;> ring

theorem spike_primitive : primitive spike stairs := by
  intro t
  unfold back spike
  by_cases e : t < 0
  · simp only [stairs,ite_eq_left e,ite_eq_left (by omega : t-2 < 0),
      ite_eq_left (by omega : t-2-2 < 0),ite_eq_right e.ne]
    norm_num
  by_cases h : t < 4
  · have p : 0 ≤ t := by omega
    interval_cases t <;> norm_num [stairs]
  simp only [stairs,ite_eq_right e,ite_eq_right (by omega : ¬t-2 < 0),
    ite_eq_right (by omega : ¬t-2-2 < 0),show (t-2)%2 = t%2 by omega,
    show (t-2-2)%2 = t%2 by omega,ite_eq_right (by omega : t ≠ 0),Int.cast_sub,Int.cast_ofNat]
  split <;> ring
end
end Explicit.Lattice.Rays
