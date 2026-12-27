import Explicit.OneException
namespace Explicit.Distribution
open Finset Real
noncomputable section

def ripple (x : ℝ) := (x-⌊x⌋₊)*(1-(x-⌊x⌋₊))
theorem ripple_bounds {x : ℝ} (h : 0 ≤ x) :
    0 ≤ ripple x ∧ ripple x ≤ x-⌊x⌋₊ ∧ ripple x ≤ 1-(x-⌊x⌋₊) := by
  have a := Nat.floor_le h
  have b := Nat.lt_floor_add_one x
  unfold ripple
  exact ⟨mul_nonneg (by linarith) (by linarith),by nlinarith,by nlinarith⟩

theorem ripple_lip {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) :
    |ripple y - ripple x| ≤ y-x := by
  obtain ⟨u,v,w⟩ := ripple_bounds a
  obtain ⟨r,s,t⟩ := ripple_bounds (a.trans b)
  rcases (Nat.floor_mono b).eq_or_lt with h|h
  · have e : ripple y - ripple x = (y-x)*(1-(x-⌊x⌋₊)-(y-⌊y⌋₊)) := by
      unfold ripple
      rw [h]; ring
    rw [e,abs_mul,abs_of_nonneg (sub_nonneg.mpr b)]
    apply mul_le_of_le_one_right (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · have e : (⌊x⌋₊:ℝ)+1 ≤ ⌊y⌋₊ := by exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith

def residual (X n : ℝ) := -1/2+n/(2*X)*ripple (X/n)
theorem residual_diff {n X : ℝ} (u : 0 < n) (v : n ≤ X) :
    |residual X (n+1)-residual X n| ≤ 1/n := by
  have t := u.trans_le v
  have a : X/(n+1) ≤ X/n := div_le_div_of_nonneg_left t.le u (by linarith)
  have b := ripple_lip (by positivity) a
  have c := ripple_bounds (show 0 ≤ X/(n+1) by positivity)
  rw [show residual X (n+1)-residual X n =
      1/(2*X)*ripple (X/(n+1)) + n/(2*X)*(ripple (X/(n+1))-ripple (X/n)) by
      unfold residual;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/(2*X)),
    abs_of_nonneg c.1,abs_of_pos (by positivity : 0 < n/(2*X)),abs_sub_comm]
  refine (add_le_add (mul_le_mul_of_nonneg_left (show ripple (X/(n+1)) ≤ 1 by linarith)
    (by positivity : 0 ≤ 1/(2*X))) (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ n/(2*X)))).trans ?_
  rw [mul_one,show n/(2*X)*(X/n-X/(n+1)) = 1/(2*(n+1)) by field_simp;ring]
  have g {x : ℝ} (a : 2*n ≤ x) := one_div_le_one_div_of_le (by positivity : 0 < 2*n) a
  linarith [g (by linarith : 2*n ≤ 2*X),g (by linarith : 2*n ≤ 2*(n+1)),
    show 1/(2*n) = 1/n/2 by ring]
end
end Explicit.Distribution
