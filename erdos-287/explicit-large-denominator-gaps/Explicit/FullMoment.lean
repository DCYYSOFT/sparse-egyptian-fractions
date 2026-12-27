import Explicit.AllChars
namespace Explicit.Distribution
open LargeGaps Real Finset Perron
open scoped Classical ComplexConjugate
noncomputable section
variable {H M p : ℕ} {l u : ℝ}

def primeResidual (x : PrimitiveChar) (l u : ℝ) :=
  primeInterval x l u - (if x = principal then ((u-l:ℝ):ℂ) else 0)

theorem principal_error (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (d : Clear (scale M) p) :
    ‖primeResidual principal l u‖ ≤ scale M * exp (-Y (scale M)/4) := by
  have z := Z_lower h m
  have g (T : ℝ) (a : l ≤ T) (b : T ≤ u) :
      ‖primeSum principal.χ T - (T:ℂ)‖ ≤ scale M * exp ((H:ℝ)^6) * exp (-Y (scale M)/3) := by
    obtain ⟨i,k⟩ := s.scope h m a b
    let _ : NeZero principal.q := ⟨by exact one_ne_zero⟩
    have y := theta_uniform h m d principal (Nat.coprime_one_right p)
      (show (principal.q:ℝ) ≤ exp (4*Z (scale M)) by
        change ((1:ℕ):ℝ) ≤ _
        rw [Nat.cast_one]
        exact one_le_exp (by linarith)) i k
    rw [ite_eq_left (show principal.q = 1 from rfl)] at y
    exact y.trans (mul_le_mul_of_nonneg_right (b.trans s.hi) (exp_pos _).le)
  rw [primeResidual,ite_eq_left rfl,primeInterval,Complex.ofReal_sub,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (g u s.ord le_rfl) (g l le_rfl s.ord)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (span_saving h m) (Nat.cast_nonneg (α := ℝ) (scale M))]

theorem full_moment (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (d : Clear (scale M) p) :
    ∑ x ∈ full (scale M) p, conductorWeight H x.q * ‖primeResidual x l u‖ ≤
      2*(scale M * exp (-Z (scale M)/10)) := by
  rw [full,sum_insert (principal_out _ _),two_mul]
  apply add_le_add
  · rw [show conductorWeight H principal.q = 1 by simp [conductorWeight,principal],one_mul]
    exact (principal_error h m s d).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [(shift_box h m).2.1,Z_lower h m])) (by positivity))
  · refine le_trans (le_of_eq ?_) (e1_prime h m s d (I := family _ _) (fun _ t => family_mem t))
    refine sum_congr rfl fun x t => ?_
    have e : x ≠ principal := fun v => principal_out _ _ (v ▸ t)
    rw [primeResidual,ite_eq_right e,sub_zero]
end
end Explicit.Distribution
