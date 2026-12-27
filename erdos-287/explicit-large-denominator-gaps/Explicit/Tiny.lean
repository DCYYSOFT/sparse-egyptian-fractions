import Explicit.ExpectBound
namespace Explicit.Lattice
open Real Mark Finset
noncomputable section
set_option maxRecDepth 8192
variable {j m r d : ℕ} {s : ℝ}

def tiny (m : ℕ) : SeqR := fun i => if (i:ℝ)/m ≤ 1/10^70 then 1 else 0

theorem tiny_pos (m : ℕ) (y : Fin d → ℕ) : 0 ≤ tally (tiny m) d y :=
  sum_nonneg fun _ _ => by unfold tiny; split <;> norm_num

theorem tiny_bad {y : Fin d → ℕ} (h : ¬good m y) : 1 ≤ tally (tiny m) d y := by
  unfold good coords at h
  push Not at h
  obtain ⟨i,t⟩ := h
  have e : tiny m (y i) = 1 := ite_eq_left t
  exact e.ge.trans (single_le_sum (f := fun k => tiny m (y k))
    (fun _ _ => by unfold tiny; split <;> norm_num) (mem_univ i))

def lost (m : ℕ) (v : SeqR) : Stat :=
  fun d y => tally (tiny m) d y*(delta v d y*delta v d y)

theorem loss_bound (p : 0 < j) (q : 0 < m) (h : 1/101 ≤ s-eps)
    (b : (m:ℝ)/10^70 < r) :
    m*expect r (lost m (profile j m s)) ≤ 101^2/10^70 := by
  have u : (0:ℝ) < m := by positivity
  let n := ⌊(m:ℝ)/10^70⌋₊
  have a : (n:ℝ) ≤ m/10^70 := Nat.floor_le (by positivity)
  have c : n < r := Nat.cast_lt.mp (a.trans_lt b)
  have t (i : ℕ) : (i:ℝ)/m ≤ 1/10^70 ↔ i ≤ n := by
    unfold n; rw [div_le_iff₀ u,one_div,inv_mul_eq_div, Nat.le_floor_iff (by positivity : (0:ℝ) ≤ m/10^70)]
  unfold lost; rw [pair_insert,← sum_subset (show Ioc 0 n ⊆ Ioc 0 r from Ioc_subset_Ioc le_rfl c.le)
    (by
      intro i y z
      have f : ¬ i ≤ n := fun l => z (mem_Ioc.mpr ⟨(mem_Ioc.mp y).1,l⟩)
      rw [tiny,ite_eq_right (mt (t i).mp f),zero_mul,zero_div]),mul_sum]
  refine (sum_le_sum (g := fun _ => (101:ℝ)^2/m) fun i l => ?_).trans ?_
  · obtain ⟨v,w⟩ := mem_Ioc.mp l
    rw [tiny,ite_eq_left ((t i).mpr w),one_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) u,
      mul_comm _ (m:ℝ)]
    exact pair_shift p q h (Nat.sub_pos_of_lt (w.trans_lt c)) i
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,← mul_div_assoc,div_le_iff₀ u]
    linarith only [a]
end
end Explicit.Lattice
