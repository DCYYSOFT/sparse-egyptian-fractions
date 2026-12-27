import Explicit.BandLimit
namespace Explicit.Lattice
open Mark Real Finset
noncomputable section
variable {i : Entry} {m k j : ℕ}

theorem band_iff (q : 0 < m) (h : 5 ≤ i.val) :
    k ∈ band m i ↔ lower i < k/m ∧ (k:ℝ)/m ≤ upper i := by
  have p : (0:ℝ) < m := by positivity
  obtain ⟨a,b,_⟩ := band_data h
  rw [band,mem_Ioc,Nat.floor_lt (mul_nonneg (by linarith : 0 ≤ lower i) p.le),
    Nat.le_floor_iff (mul_nonneg (by linarith : 0 ≤ upper i) p.le),
    lt_div_iff₀ p,div_le_iff₀ p]

theorem band_range (q : 0 < m) (h : 5 ≤ i.val) (u : k ∈ band m i) :
    0 < k ∧ k ≤ m ∧ s i*m ≤ ((m-k:ℕ):ℝ) := by
  have p : (0:ℝ) < m := by positivity
  obtain ⟨a,b⟩ := (band_iff q h).mp u
  rw [div_le_iff₀ p] at b
  have t := mul_lt_mul_of_pos_right (supported i).2.2.2 p
  have v : k ≤ m := Nat.cast_le.mp (show (k:ℝ) ≤ m by linarith)
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp u).1,v,?_⟩
  rw [Nat.cast_sub v]
  linarith [mul_lt_mul_of_pos_right (supported i).2.2.1 p]

theorem band_diff {t : ℝ} (q : 0 < m) (h : 5 ≤ i.val) (u : k ∈ band m i)
    (v : eps < t) (w : t ≤ s i) :
    stepDiff k (profile j m t) = profile j m t := by
  funext l
  have b := w.trans ((band_data h).2.2.le.trans ((band_iff q h).mp u).1.le)
  have e : t ≤ ((k+l:ℕ):ℝ)/m :=
    b.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k l)) (by positivity))
  simp only [stepDiff,profile,ramp_empty v e,sub_zero]

theorem band_insert (q : 0 < m) (h : 5 ≤ i.val) (j : ℕ) :
    expect m (raw i j m) =
      ∑ k ∈ band m i, pair (m-k) (profile j m (s i)) (profile j m (z i))/k := by
  unfold raw
  simp_rw [mark_tally h]
  rw [pair_insert]
  have t : band m i ⊆ Ioc 0 m := fun k u =>
    mem_Ioc.mpr ⟨(band_range q h u).1,(band_range q h u).2.1⟩
  rw [← sum_subset t (by
    intro k _ l
    rw [markWeight,ite_eq_right (mt (band_iff q h).mpr l),zero_mul,zero_div])]
  refine sum_congr rfl fun k u => ?_
  obtain ⟨a,b,_⟩ := supported i
  rw [markWeight,ite_eq_left ((band_iff q h).mp u),one_mul,
    band_diff q h u (a.trans_le b) le_rfl,band_diff q h u a b]
end
end Explicit.Lattice
