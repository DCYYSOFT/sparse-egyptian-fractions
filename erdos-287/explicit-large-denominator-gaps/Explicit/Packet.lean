import Explicit.BendRange
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {m j k : ℕ} {s : ℝ} {i : ℤ}

structure Fine (m : ℕ) : Prop where
  pos : 0 < m
  fine : 1 ≤ eps*m

structure Radius (s : ℝ) : Prop where
  low : 1/101 ≤ s-eps
  high : s ≤ 1/2

theorem Radius.pos (h : Radius s) : eps < s := by linarith [h.low]

def node (m : ℕ) (x : ℝ) (i : ℤ) := Close 1 (3*eps) ((i:ℝ)/m) x

theorem node.upper {x : ℝ} (q : Fine m) (h : node m x i) : i ≤ m := by
  have e := (le_of_abs_le h.left)
  rw [div_le_one (Nat.cast_pos.mpr q.pos)] at e
  exact_mod_cast e

theorem node.size {x : ℝ} (q : Fine m) (h : node m x i) :
    (i:ℝ) ≤ (x+3*eps)*m :=
  (div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mp (by linarith [(abs_le.mp h.gap).2])

theorem near_pair (q : Fine m) (h : Radius s) {n : ℕ} (l : k ≤ m)
    (u : curvature j m s n ≠ 0) :
    node m (s-k/m) ((n:ℤ)+1-k) ∧ node m (s-k/m) ((n:ℤ)+1-k-1) := by
  have a : (0:ℝ) < m := Nat.cast_pos.mpr q.pos
  have y : (n+2:ℝ) > (s-eps)*m := lt_of_not_ge (fun t => u (bend_low q.pos h.pos j t))
  have z : (n:ℝ) < s*m := lt_of_not_ge fun t => u (by
    rw [curvature,slope_zero q.pos h.pos t,slope_zero q.pos h.pos
      (t.trans (Nat.cast_le.mpr (Nat.le_succ n))),sub_zero])
  have f := mul_le_mul_of_nonneg_right h.high a.le
  have g := mul_le_mul_of_nonneg_right (eps_pos.trans h.pos).le a.le
  have t := q.fine
  have e : eps = 1/10^24 := rfl
  have b : (k:ℝ) ≤ m := by exact_mod_cast l
  have c : 0 ≤ (n:ℝ) := by positivity
  have d : 0 ≤ (k:ℝ) := by positivity
  have t2 := q.fine; rw [e] at t
  constructor <;> constructor <;> rw [abs_le] <;> push_cast <;>
    constructor <;> field_simp <;> linarith
end
end Explicit.Lattice.Rays
