import Explicit.FourDiff
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {m j : ℕ} {s : ℝ}
set_option maxRecDepth 8192

def fourth (a b c d : SeqR) : Stat := fun e y =>
  delta a e y*delta b e y*delta c e y*delta d e y

theorem symm_fourth (a b c d : SeqR) : symmetric (fourth a b c d) := by
  intro e y z h
  simp only [fourth,symm_delta a e y z h,symm_delta b e y z h,symm_delta c e y z h,
    symm_delta d e y z h]

theorem insert_quad (u a b c d : SeqR) (r : ℕ) :
    expect r (fun e y => tally u e y*fourth a b c d e y) =
      ∑ k ∈ Ioc 0 r, u k*
        quad (r-k) (stepDiff k a) (stepDiff k b) (stepDiff k c) (stepDiff k d)/k := by
  rw [insertion u (symm_fourth a b c d)]
  refine sum_congr rfl fun k _ => ?_
  have h : prepend k (fourth a b c d) =
      fourth (stepDiff k a) (stepDiff k b) (stepDiff k c) (stepDiff k d) := by
    funext e y
    simp only [prepend,fourth,delta_cons]
  rw [h]
  rfl

def penalty (m : ℕ) (f : SeqR) : Stat := fun e y => tally (tiny m) e y*fourth f f f f e y

theorem penalty_bound (v : 0 < j) (q : Fine m) (h : Radius s) (b : s ≤ 0.49) :
    m*expect m (penalty m (soft j m s)) ≤ 2*10^11/10^70 := by
  have u : (0:ℝ) < m := Nat.cast_pos.mpr q.pos
  let n := ⌊(m:ℝ)/10^70⌋₊
  have a : (n:ℝ) ≤ m/10^70 := Nat.floor_le (by positivity)
  have c : n < m := Nat.cast_lt.mp (show (n:ℝ) < m by linarith)
  have t (i : ℕ) : (i:ℝ)/m ≤ 1/10^70 ↔ i ≤ n := by
    unfold n; rw [div_le_iff₀ u,one_div,inv_mul_eq_div,Nat.le_floor_iff (by positivity : (0:ℝ) ≤ m/10^70)]
  unfold penalty
  rw [insert_quad,← sum_subset (show Ioc 0 n ⊆ Ioc 0 m from Ioc_subset_Ioc le_rfl c.le)
    (by
      intro i y z
      have f : ¬ i ≤ n := fun l => z (mem_Ioc.mpr ⟨(mem_Ioc.mp y).1,l⟩)
      rw [tiny,ite_eq_right (mt (t i).mp f),zero_mul,zero_div]),mul_sum]
  refine (sum_le_sum (g := fun _ => 2*(10:ℝ)^11/m) fun i l => ?_).trans ?_
  · obtain ⟨p,w⟩ := mem_Ioc.mp l
    have g := w.trans c.le
    have e : room m (m-i) s s s s := by
      rw [room,Nat.cast_sub g]
      unfold eps
      linarith only [u,a,(Nat.cast_le.mpr w : (i:ℝ) ≤ n),mul_le_mul_of_nonneg_right b u.le]
    rw [tiny,ite_eq_left ((t i).mpr w),one_mul,← mul_div_assoc,div_le_iff₀ (by positivity),
      div_mul_eq_mul_div,mul_div_assoc]
    exact le_of_abs_le (four_diff v q h p g e)
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,← mul_div_assoc,div_le_iff₀ u]
    linarith only [a]
end
end Explicit.Lattice.Rays
