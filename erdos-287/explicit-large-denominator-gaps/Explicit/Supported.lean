import Explicit.LongShell
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M A B R : ℕ} {I : Finset PrimitiveChar}

structure Supported (N : ℕ) (a : ArithmeticFunction ℝ) : Prop where
  zero : ∀ n ≤ switch N, a n = 0
  bound : ∀ {S : Finset ℕ} {X : ℕ}, bounded S X → log X ≤ log N →
    size S (afVal a) ≤ √X * exp (Z N/100)

theorem sq_log (h : 10000 ≤ H) (m : onset H ≤ M) {X : ℕ} (t : log X ≤ log (scale M)) :
    (1+log X)^2 ≤ exp (Z (scale M)/100) := by
  have a := pow_le_pow_left₀ (by linarith [log_natCast_nonneg X] : 0 ≤ 1+log X)
    ((add_le_add le_rfl t).trans (log_small h m)) 2
  rw [← exp_nat_mul] at a
  exact a.trans (exp_le_exp.mpr (by push_cast;linarith [Z_lower h m]))

theorem mu_support (h : 10000 ≤ H) (m : onset H ≤ M) :
    Supported (scale M) (longMu (switch (scale M))) :=
  ⟨fun _ t => longMu_short t,fun v t =>
    (mu_size _ v).trans (mul_le_mul_of_nonneg_left (sq_log h m t) (sqrt_nonneg _))⟩

theorem lambda_support (h : 10000 ≤ H) (m : onset H ≤ M) :
    Supported (scale M) (longLambda (switch (scale M))) :=
  ⟨fun n t => by rw [longLambda_value,ite_eq_left t],fun v t =>
    (lambda_size _ v).trans (mul_le_mul_of_nonneg_left (sq_log h m t) (sqrt_nonneg _))⟩

theorem supported_shell (h : 10000 ≤ H) (m : onset H ≤ M)
    {a b : ArithmeticFunction ℝ} (i : Supported (scale M) a) (j : Supported (scale M) b)
    {l r : ℕ} (v : l ≤ r) {S T : Finset ℕ} (f : bounded S A) (g : bounded T B)
    (s : LongRange (scale M) A B R) (w : ∀ x ∈ I, R ≤ 2*x.q ∧ x.q ≤ R) :
    ∑ x ∈ I, ‖sharpBlock S T (afVal a) (afVal b) l r x‖ / x.q ≤
      scale M * exp (-9*Z (scale M)/10) := by
  have rp : 0 < R := Nat.cast_pos.mp ((exp_pos _).trans_le s.low)
  have z : 0 ≤ Z (scale M) := by linarith [Z_lower h m]
  exact (shell rp w _ _ _ _ v f g).trans (long_num h m s (size_nn _ _) (size_nn _ _)
    (i.bound f (by linarith [s.log_left z])) (j.bound g (by linarith [s.log_right z])))
end
end Explicit.Distribution
