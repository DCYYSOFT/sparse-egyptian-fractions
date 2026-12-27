import Explicit.DoubleSelect
namespace Explicit.Lattice.Rays
open Real Finset Mark Filter Topology
noncomputable section
variable {i k : Entry} {m n j : ℕ}

theorem weighted_diff (m : ℕ) (i : Entry) {f g : ℕ → ℝ} {B : ℝ}
    (p : ∀ n ∈ band m i, |f n-g n| ≤ B) :
    |weighted m i f-weighted m i g| ≤ bandSum m i*B := by
  rw [weighted,weighted,← sum_sub_distrib,bandSum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n t => ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (p _ t) (by positivity)

theorem weighted_const (m : ℕ) (i : Entry) (x : ℝ) :
    weighted m i (fun _ => x) = bandSum m i*x := by
  simp only [weighted,bandSum,sum_mul,div_mul_eq_mul_div,one_mul]

theorem weighted_approx (m : ℕ) (i : Entry) {f : ℕ → ℝ} {x B : ℝ}
    (p : ∀ n ∈ band m i, |f n-x| ≤ B) :
    |weighted m i f-bandSum m i*x| ≤ bandSum m i*B := by
  rw [← weighted_const]
  exact weighted_diff _ _ p

def ratio (i : Entry) := log (upper i/lower i)
theorem ratio_bound (a : 5 ≤ i.val) : ratio i < 2 := by
  obtain ⟨x,y,_⟩ := band_data a
  have v : 0 < lower i := by linarith
  refine (log_le_sub_one_of_pos (div_pos (v.trans y) v)).trans_lt ?_
  rw [sub_lt_iff_lt_add,div_lt_iff₀ v]
  linarith [(Mark.supported i).2.2.2]

theorem band_bound (a : 5 ≤ i.val) : ∀ᶠ m in atTop, bandSum m i ≤ 2 :=
  (band_limit a).eventually (ge_mem_nhds (ratio_bound a))

theorem one_room (q : Fine m) (p : 5 ≤ i.val) (t : n ∈ band m i) (k : Entry) :
    room m (m-n) (s i) (z i) (s k) (z k) := by
  have a := band_small q p t
  have y : (0:ℝ) < m := Nat.cast_pos.mpr q.pos
  have u := (div_le_iff₀ y).mp ((band_iff q.pos p).mp t).2
  have w : s k+z k ≤ 0.98 := by linarith [upper_s k,(Mark.supported k).2.1]
  rw [room,Nat.cast_sub (by omega : n ≤ m)]
  unfold eps
  linarith only [y,u,congrArg (· * (m:ℝ)) (mark_support p).1,
    mul_le_mul_of_nonneg_right w y.le,(show 2*(n:ℝ) < m by exact_mod_cast a)]
end
end Explicit.Lattice.Rays
