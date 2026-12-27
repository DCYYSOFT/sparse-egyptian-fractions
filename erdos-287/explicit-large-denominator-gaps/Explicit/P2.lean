import Explicit.PsiUniform
import Explicit.ThetaDifference
namespace Explicit.Perron
open Real Distribution LargeGaps Finset
noncomputable section
variable {H M p : ℕ} {T : ℝ}

theorem theta_uniform (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (x : PrimitiveChar) [NeZero x.q] (c : p.Coprime x.q)
    (v : (x.q:ℝ) ≤ exp (4*Z (scale M))) (t : 0 < T)
    (s : Scope (Y (scale M)) (log T)) :
    ‖primeSum x.χ T - (if x.q = 1 then (T:ℂ) else 0)‖ ≤
      T * exp (-(Y (scale M))/3) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Ioc 0 ⌊T⌋₊, twisted x.χ n) _).trans ?_
  rw [norm_sub_rev (primeSum _ _)]
  refine (add_le_add (prime_diff_small x.χ t s) (psi_uniform h m d x c v t s)).trans ?_
  rw [← mul_add,← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ t.le
  have w : 2 ≤ exp (Y (scale M)/6) := by linarith [add_one_le_exp (Y (scale M)/6),s.big]
  exact (mul_le_mul_of_nonneg_right w (exp_pos _).le).trans_eq
    (by rw [← exp_add];congr 1;ring)

theorem p2 (h : 10000 ≤ H) (m : onset H ≤ M) :
    ∃ p : ℕ, (p ≠ 1 → p.Prime ∧ H^2 < p) ∧ Clear (scale M) p ∧
      ∀ x : PrimitiveChar, p.Coprime x.q → (x.q:ℝ) ≤ exp (4*Z (scale M)) →
      ∀ T : ℝ, 0 < T → log (scale M)/(2*10^70) ≤ log T → log T ≤ 2*log (scale M) →
      ‖(∑ n ∈ Ioc 0 ⌊T⌋₊, twisted x.χ n) - (if x.q = 1 then (T:ℂ) else 0)‖ ≤
        T * exp (-(Y (scale M))/2) ∧
      ‖primeSum x.χ T - (if x.q = 1 then (T:ℂ) else 0)‖ ≤
        T * exp (-(Y (scale M))/3) := by
  obtain ⟨p,w,d⟩ := uniform_prime h m
  refine ⟨p,w,d,fun x c v T t a b => ?_⟩
  let _ : NeZero x.q := ⟨x.pos.ne'⟩
  have s := scope_of_range h m a b
  exact ⟨psi_uniform h m d x c v t s,theta_uniform h m d x c v t s⟩
end
end Explicit.Perron
