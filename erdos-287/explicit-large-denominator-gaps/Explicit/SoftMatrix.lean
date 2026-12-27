import Explicit.FourLoss
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {m j : ℕ}
theorem radius_s (i : Entry) : Radius (s i) := ⟨(ramp_support i).2,(Mark.supported i).2.2.1.le⟩
theorem radius_z (i : Entry) : Radius (z i) :=
  ⟨(ramp_support i).1,(Mark.supported i).2.1.trans (radius_s i).high⟩
theorem upper_s (i : Entry) : s i ≤ 0.49 := by
  have u : (first i:ℝ) ≤ 486451750 := by exact_mod_cast (intervals i).2.2.1
  unfold s
  linarith

def row (i : Entry) (j m : ℕ) : Stat := fun d y =>
  Mark.multiplicity i univ (coords m y)*
    (delta (soft j m (s i)) d y*delta (soft j m (z i)) d y)
def joint (i k : Entry) (j m : ℕ) : Stat := fun d y => row i j m d y*row k j m d y
open scoped Classical in
def restrict (m : ℕ) (f : Stat) : Stat := fun d y => if good m y then f d y else 0

def cost (i : Entry) (j m : ℕ) : Stat := fun d y =>
  penalty m (soft j m (s i)) d y+penalty m (soft j m (z i)) d y

theorem cost_bound (v : 0 < j) (q : Fine m) (i : Entry) :
    m*expect m (cost i j m) ≤ 4*10^11/10^70 := by
  unfold cost
  rw [expect_add,mul_add]
  exact (add_le_add (penalty_bound v q (radius_s i) (upper_s i))
    (penalty_bound v q (radius_z i) ((Mark.supported i).2.1.trans (upper_s i)))).trans (by norm_num)

theorem row_sq {d : ℕ} {y : Fin d → ℕ} (q : Fine m) (h : ∑ a, y a = m)
    (i : Entry) (j : ℕ) (e : ¬good m y) : (row i j m d y)^2 ≤ 25*cost i j m d y := by
  have t := tiny_bad e
  have u := mark_count q.pos h i
  have w : (Mark.multiplicity i univ (coords m y))^2 ≤ 25 := by
    nlinarith [abs_le.mp u]
  let x := delta (soft j m (s i)) d y
  let z := delta (soft j m (z i)) d y
  rw [row,mul_pow]
  refine (mul_le_mul_of_nonneg_right w (sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have g : (x*z)^2 ≤ tally (tiny m) d y*(x^4+z^4) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) t)
    nlinarith [sq_nonneg (x^2-z^2),sq_nonneg (x*z)]
  unfold cost penalty fourth
  unfold x z at g
  exact g.trans_eq (by ring)
end
end Explicit.Lattice.Rays
