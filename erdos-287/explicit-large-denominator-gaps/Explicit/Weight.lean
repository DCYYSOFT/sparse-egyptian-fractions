import Explicit.Relative
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
namespace Explicit
open Geometry Finset Real MeasureTheory
noncomputable section
variable {k H p M : ℕ}
def coord (N d : ℕ) := log d / log N
def rough (N n : ℕ) : Prop := ∀ q ∈ n.primeFactors, 1/10^70 < coord N q
namespace Design
variable (D : Design k H p)
def grid (N : ℕ) := (D.window N).filter fun n => n ≡ D.c [MOD D.modulus]
def density (l : 1940400 ≤ log H) (x : Label k → ℝ) :=
  (∏ a, (D.slice l).g (x a)) * D.cut.f (∑ a, x a)
def tailIntegral (l : 1940400 ≤ log H) (y : Label k → ℝ) :=
  ∫ x in Set.Ici y, D.density l x
def tuples (n : ℕ) :=
  Fintype.piFinset fun a => (D.F n a).divisors.filter fun d => d.Coprime D.forbidden
def sieveSum (l : 1940400 ≤ log H) (N n : ℕ) :=
  ∑ d ∈ D.tuples n, (∏ a, (ArithmeticFunction.moebius (d a):ℝ)) *
    D.tailIntegral l (fun a => coord N (d a))
def weights (l : 1940400 ≤ log H) (N : ℕ) : Weights ℕ where
  space := D.grid N
  w n := (D.sieveSum l N n)^2
  nn _n _ := sq_nonneg _

theorem tail_zero (l : 1940400 ≤ log H) {y : Label k → ℝ} (h : delta ≤ ∑ a, y a) :
    D.tailIntegral l y = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x m
  unfold density
  rw [D.cut.vanish _ (h.trans (sum_le_sum fun i _ => m i)),mul_zero]

theorem beyond (l : 1940400 ≤ log H) {y : Label k → ℝ}
    (a : Label k) (h : unitLength H * cutoff H ≤ y a) : D.tailIntegral l y = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x m
  unfold density
  rw [prod_eq_zero (mem_univ a) ?_,zero_mul]
  have b := unit_pos D.dim_pos l
  have t : 0 < cutoff H := exp_pos _
  change decay _ (x a) * Smoothing.step (unitLength H * (cutoff H/2)) (unitLength H*cutoff H) (1000*H) (x a) = 0
  rw [Smoothing.step_zero (by nlinarith : unitLength H * (cutoff H/2) < unitLength H*cutoff H) (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) (h.trans (m a)),mul_zero]
end Design
end
end Explicit
