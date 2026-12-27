import Explicit.EnergyGap
namespace Explicit.Lattice
open Real Mark Finset
noncomputable section
variable {j m r : ℕ} {s t : ℝ}

theorem pair_main (p : 0 < j) (q : 0 < m) (h : 1/101 ≤ t-eps)
    (u : t ≤ s) (e : s*m ≤ r) (w : 1 ≤ eps*m) :
    |m*pair r (profile j m s) (profile j m t) - 1/s| ≤ 1/10^18 := by
  have y : (0:ℝ) < m := Nat.cast_pos.mpr q
  have z : eps < t := by linarith
  have a : 0 < s := by linarith [eps_pos]
  have b : 0 < r := Nat.cast_pos.mp ((mul_pos a y).trans_le e)
  rw [pair_identity b]
  obtain ⟨v,i,k⟩ := inverse_shift (show 1/101 ≤ s-eps by linarith)
  obtain ⟨f,g⟩ := energy_gap p q z u e (inverse_shift h).2.1
  have c : (⌈s*m⌉₊:ℝ)*(1/(s-eps)) - m ≤ 202*eps*m := by
    have d := Nat.ceil_lt_add_one (mul_pos a y).le
    have j : 0 < s-eps := by linarith
    have l := mul_le_mul_of_nonneg_right
      (show (⌈s*m⌉₊:ℝ) ≤ (s-eps)*m + 2*eps*m by linarith) (by positivity : 0 ≤ 1/(s-eps))
    rw [add_mul,mul_right_comm (s-eps),mul_one_div_cancel j.ne'] at l
    linarith only [l,mul_le_mul_of_nonneg_left i (by have := eps_pos;positivity : 0 ≤ 2*eps*m)]
  have d := le_of_mul_le_mul_left (show (m:ℝ)*(1/(s-eps)-
      m*energy r (profile j m s) (profile j m t)) ≤ m*(101*202*eps) by
      linarith only [g,c]) y
  rw [abs_le]
  have t' : eps = 1/10^24 := rfl
  constructor <;> linarith only [v,k,f,d,t']
end
end Explicit.Lattice
