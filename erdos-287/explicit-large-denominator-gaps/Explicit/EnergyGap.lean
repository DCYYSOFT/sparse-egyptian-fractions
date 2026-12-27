import Explicit.SlopeSum
namespace Explicit.Lattice
open Mark Real Finset
noncomputable section
variable {j m r : ℕ} {s t : ℝ}

theorem energy_gap (p : 0 < j) (q : 0 < m) (h : eps < t) (u : t ≤ s)
    (e : s*m ≤ r) (b : 1/(t-eps) ≤ 101) :
    let A := 1/(s-eps)
    let E := energy r (profile j m s) (profile j m t)
    0 ≤ A-m*E ∧ m*(A-m*E) ≤ 101*(⌈s*m⌉₊*A-m) := by
  intro A E
  let k := ⌈s*m⌉₊
  have z := h.trans_le u
  have v := (Nat.le_ceil (s*m))
  have y := slope_sum p q h ((mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans v)
  have w := slope_sum p q z v
  have a := (shorten (t := t) q z e j).symm.trans (slope_pair j m r s t)
  have eq : ∑ i ∈ range k, (A-slope j m s i)*slope j m t i = m*(A-m*E) := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum]
    rw [y,a]
    unfold E
    ring
  have f (i : ℕ) : 0 ≤ A-slope j m s i := sub_nonneg.mpr (slope_bound p q z i).2
  constructor
  · apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr q : (0:ℝ) < m)
    rw [← eq]
    exact sum_nonneg fun i _ => mul_nonneg (f i) (slope_bound p q h i).1
  · rw [← eq]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((slope_bound p q h i).2.trans b) (f i)).trans_eq ?_
    rw [← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,w,mul_comm]

theorem inverse_shift (h : 1/101 ≤ s-eps) :
    1/s ≤ 1/(s-eps) ∧ 1/(s-eps) ≤ 101 ∧ 1/(s-eps) ≤ 1/s+10^5*eps := by
  have p : 0 < s-eps := by linarith
  have a : 0 < s := by linarith [eps_pos]
  have b : 1/(s-eps) ≤ 101 := (div_le_iff₀ p).mpr (by linarith)
  have y := one_div_le_one_div_of_le p (sub_le_self s eps_pos.le)
  refine ⟨y,b,?_⟩
  have z : 1/(s-eps) = 1/s + eps*(1/(s-eps)*(1/s)) := by field_simp;ring
  rw [z]
  have j := mul_le_mul b (y.trans b) (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left j eps_pos.le,eps_pos]
end
end Explicit.Lattice
