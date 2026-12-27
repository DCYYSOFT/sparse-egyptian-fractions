import Explicit.HingeIdentity
namespace Explicit.Lattice.Rays
noncomputable section

def plus (t : ℤ) : ℝ := (t.toNat:ℝ)
theorem plus_eq (t : ℤ) : plus t = max (t:ℝ) 0 := by
  unfold plus
  by_cases h : 0 ≤ t
  · rw [max_eq_left (by exact_mod_cast h : 0 ≤ (t:ℝ))]
    exact_mod_cast Int.toNat_of_nonneg h
  · rw [max_eq_right (by exact_mod_cast le_of_not_ge h : (t:ℝ) ≤ 0),show t.toNat = 0 by omega,
      Nat.cast_zero]

theorem cubic_knot (x : ℤ) :
    cubic (x-2) = (plus x^3-(if x%2 = 0 then 4 else 1)*plus x)/24 := by
  rw [cubic,plus_eq]
  by_cases h : x ≤ 0
  · rw [ite_eq_left (by omega : x-2 < 0),max_eq_right (by exact_mod_cast h : (x:ℝ) ≤ 0)]
    ring
  rw [max_eq_left (by exact_mod_cast le_of_not_ge h : (0:ℝ) ≤ x)]
  by_cases u : x = 1
  · subst x;norm_num
  rw [ite_eq_right (by omega : ¬x-2 < 0),show (x-2)%2 = x%2 by omega]
  push_cast
  split <;> ring

theorem bonus_knot (x i : ℤ) (h : 1 ≤ i) :
    bonus (i-1) (x-2) =
      let u := min (2*(i:ℝ)) (plus x)
      if x%2 = 0 then (u^3-4*u)/48 else 0 := by
  unfold bonus
  dsimp only
  rw [show (x-2)%2 = x%2 by omega]
  split
  next p =>
    by_cases t : x ≤ 0
    · rw [show (min (i-1) ((x-2)/2)).toNat = 0 by omega,plus,
        show x.toNat = 0 by omega,Nat.cast_zero,min_eq_right (by
          have y : (1:ℝ) ≤ i := by exact_mod_cast h
          linarith : (0:ℝ) ≤ 2*i)]
      ring
    have e : 2*((min (i-1) ((x-2)/2)).toNat:ℝ)+2 = min (2*(i:ℝ)) (plus x) := by
      unfold plus
      exact_mod_cast (show 2*((min (i-1) ((x-2)/2)).toNat:ℤ)+2 =
        min (2*i) (x.toNat:ℤ) by omega)
    rw [← e]
    ring
  · rfl
end
end Explicit.Lattice.Rays
