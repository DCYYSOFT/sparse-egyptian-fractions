import Explicit.PairIdentity
namespace Explicit.Lattice
open Mark Real Finset MeasureTheory
noncomputable section
variable {j m : ℕ} {s x y : ℝ}

theorem drop_range (p : 0 < j) (h : eps < s) (g : x ≤ y) :
    0 ≤ ramp j s x-ramp j s y ∧ ramp j s x-ramp j s y ≤ (y-x)/(s-eps) := by
  have e : s-eps ≤ s := by linarith [eps_pos]
  have v : Continuous (mix j s) := (Smoothing.bump_diff _ _ _).continuous
  have a := (ramp_int j h x).sub (ramp_int j h y)
  unfold ramp
  rw [← intervalIntegral.integral_sub (ramp_int j h x) (ramp_int j h y)]
  constructor
  · apply intervalIntegral.integral_nonneg e
    intro t i
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (max_le_max
      (sub_le_sub_left (div_le_div_of_nonneg_right g (by linarith [i.1] : 0 ≤ t)) 1)
      le_rfl) (mix_pos p s t))
  · refine (intervalIntegral.integral_mono_on e a
      ((show Continuous (fun t => mix j s t*((y-x)/(s-eps))) by fun_prop).intervalIntegrable _ _)
      ?_).trans_eq ?_
    · intro t i
      simp only [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (mix_pos p s t)
      refine le_trans ?_ (div_le_div_of_nonneg_left (sub_nonneg.mpr g) (sub_pos.mpr h) i.1)
      have z := le_max_left (1-y/t) 0
      have w := le_max_right (1-y/t) 0
      rw [sub_le_iff_le_add]
      exact max_le (by rw [sub_div];linarith)
        (add_nonneg (div_nonneg (sub_nonneg.mpr g) (by linarith [i.1])) w)
    · rw [intervalIntegral.integral_mul_const,mix_mass p,one_mul]

def profile (j m : ℕ) (s : ℝ) : SeqR := fun i => ramp j s (i/m)
def slope (j m : ℕ) (s : ℝ) (i : ℕ) := m*(profile j m s i-profile j m s (i+1))

theorem slope_bound (p : 0 < j) (q : 0 < m) (h : eps < s) (i : ℕ) :
    0 ≤ slope j m s i ∧ slope j m s i ≤ 1/(s-eps) := by
  have a : (0:ℝ) < m := Nat.cast_pos.mpr q
  have r := drop_range p h (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ i)) a.le)
  refine ⟨mul_nonneg a.le r.1,(mul_le_mul_of_nonneg_left r.2 a.le).trans_eq ?_⟩
  rw [Nat.cast_add_one,← sub_div,add_sub_cancel_left,← mul_div_assoc,mul_div_cancel₀ _ a.ne']
end
end Explicit.Lattice
