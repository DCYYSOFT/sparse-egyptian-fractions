import Explicit.AbelIntegral
namespace Explicit.Products
open Real Distribution LargeGaps Finset Perron Design
noncomputable section
variable {H M : ℕ} {a b : ℝ}

theorem total_theta (T : ℝ) :
    (totalAt thetaWeight T:ℂ) = primeSum principal.χ T := by
  rw [prime_prefix,SieveBound.block,totalAt,Complex.ofReal_sum,
    ← sum_Ioc_add_eq_sum_Icc (Nat.zero_le _)]
  simp only [principal_val,mul_one,logWeight]
  simp [thetaWeight,Nat.not_prime_zero]

theorem theta_uniform (h : 10000 ≤ H) (m : onset H ≤ M)
    (p : 0 < a) (l : log (scale M)/10^70 ≤ log a) (u : log a ≤ 2*log (scale M)) :
    |totalAt thetaWeight a - a| ≤ a*exp (-Y (scale M)/3) := by
  obtain ⟨q,_,d⟩ := uniform_prime h m
  have z := Z_lower h m
  let _ : NeZero principal.q := ⟨by exact one_ne_zero⟩
  have g := Perron.theta_uniform h m d principal (Nat.coprime_one_right q)
    (show (principal.q:ℝ) ≤ exp (4*Z (scale M)) by
      change ((1:ℕ):ℝ) ≤ _
      rw [Nat.cast_one]
      exact one_le_exp (by linarith)) p
    (scope_of_range h m (by linarith [Design.log_ten h m]) u)
  rw [ite_eq_left (show principal.q = 1 from rfl),← total_theta,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at g
  exact g

structure Strip (N : ℕ) (a b : ℝ) : Prop where
  pos : 0 < a
  low : log N/10^70 ≤ log a
  ord : a ≤ b
  high : log b ≤ 2*log N

theorem Strip.one_log (h : 10000 ≤ H) (m : onset H ≤ M) (s : Strip (scale M) a b) :
    1 ≤ log a := by linarith [s.low,cutoff_floor h m,Z_lower h m]

theorem Strip.error (h : 10000 ≤ H) (m : onset H ≤ M) (s : Strip (scale M) a b)
    (x : ℝ) (t : x ∈ Set.Icc a b) :
    |totalAt thetaWeight x - x| ≤ x*exp (-Y (scale M)/3) :=
  theta_uniform h m (s.pos.trans_le t.1) (s.low.trans (log_le_log s.pos t.1))
    ((log_le_log (s.pos.trans_le t.1) t.2).trans s.high)
end
end Explicit.Products
