import Explicit.KnotCubic
namespace Explicit.Lattice.Rays
noncomputable section
def phase (t : ℤ) : ℝ := if t%2 = 0 then 1/48 else 0
def shape (β i j k l : ℝ) :=
  let x := max (k-l+j+i) 0
  let y := max (k-l+j-i) 0
  k*j*i-(x^3-y^3)/24+β*min (2*i) x^3

theorem phase_range (t : ℤ) : 0 ≤ phase t ∧ phase t ≤ 1/48 := by
  unfold phase; split <;> norm_num

theorem phase_step (t : ℤ) : phase t+phase (t-1) = 1/48 := by
  unfold phase
  split_ifs <;> first | norm_num1;done | omega

variable {M : ℝ}

theorem cubic_error {x : ℤ} (p : 0 ≤ M) (h : (x:ℝ) ≤ 2*M) :
    |cubic (x-2)-plus x^3/24| ≤ M := by
  have a : 0 ≤ plus x := by unfold plus;positivity
  have b : plus x ≤ 2*M := by rw [plus_eq];exact max_le h (by positivity)
  rw [cubic_knot,abs_le]
  split <;> constructor <;> linarith

theorem bonus_error {x i : ℤ} (h : 1 ≤ i) (q : (i:ℝ) ≤ M) :
    |bonus (i-1) (x-2)-phase x*min (2*(i:ℝ)) (plus x)^3| ≤ M := by
  have u : (1:ℝ) ≤ i := by exact_mod_cast h
  have a : 0 ≤ min (2*(i:ℝ)) (plus x) := le_min (by linarith) (by unfold plus;positivity)
  have b := min_le_left (2*(i:ℝ)) (plus x)
  rw [bonus_knot x i h,phase,abs_le]
  dsimp only
  split <;> constructor <;> linarith
end
end Explicit.Lattice.Rays
