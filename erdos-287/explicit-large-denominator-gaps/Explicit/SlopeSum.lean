import Explicit.RampDrop
namespace Explicit.Lattice
open Mark Real Finset
noncomputable section
variable {j m r : ℕ} {s : ℝ}
theorem slope_zero (q : 0 < m) (h : eps < s) {i : ℕ} (e : s*m ≤ i) :
    slope j m s i = 0 := by
  have a : (0:ℝ) < m := Nat.cast_pos.mpr q
  unfold slope profile
  rw [ramp_empty h ((le_div_iff₀ a).mpr e),ramp_empty h ((le_div_iff₀ a).mpr
    (e.trans (Nat.cast_le.mpr (Nat.le_succ _)))),sub_zero,mul_zero]

theorem slope_sum (p : 0 < j) (q : 0 < m) (h : eps < s) (e : s*m ≤ r) :
    ∑ i ∈ range r, slope j m s i = m := by
  unfold slope
  rw [← mul_sum]
  have b := sum_range_sub (profile j m s) r
  rw [← neg_inj,← sum_neg_distrib] at b
  simp only [neg_sub] at b
  rw [b,profile,profile,Nat.cast_zero,zero_div,ramp_zero p,ramp_empty h
    ((le_div_iff₀ (Nat.cast_pos.mpr q)).mpr e),sub_zero,mul_one]

theorem slope_pair (j m r : ℕ) (s t : ℝ) :
    ∑ i ∈ range r, slope j m s i * slope j m t i =
      m*(m*energy r (profile j m s) (profile j m t)) := by
  rw [energy,mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by unfold slope;ring

theorem shorten {t : ℝ} (q : 0 < m) (h : eps < s) (e : s*m ≤ r) (j : ℕ) :
    ∑ i ∈ range r, slope j m s i * slope j m t i =
      ∑ i ∈ range ⌈s*m⌉₊, slope j m s i * slope j m t i := by
  symm
  refine sum_subset (range_mono (Nat.ceil_le.mpr e)) ?_
  intro i _ v
  rw [slope_zero q h (Nat.ceil_le.mp (le_of_not_gt (mt mem_range.mpr v))),zero_mul]
end
end Explicit.Lattice
