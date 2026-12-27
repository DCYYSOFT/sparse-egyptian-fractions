import Explicit.Euler
namespace Explicit.Local
open Real Finset
noncomputable section
variable {H E : ℕ}
def tail (H n : ℕ) := 2*(H:ℝ)^2 / ↑(max (H^2) n)

theorem successive {x : ℝ} (p : 0 < x) : (1/(x+1))^2 ≤ 1/x - 1/(x+1) := by
  field_simp
  linarith

theorem tail_step (h : 2 ≤ H) (e : ∀ q : ℕ, q.Prime → q ≤ H^2 → q ∣ E)
    (n : ℕ) : term H E (n+1) ≤ tail H n - tail H (n+1) := by
  by_cases t : n+1 ≤ H^2
  · rw [tail,tail,max_eq_left t,max_eq_left (by omega),sub_self,term]
    split
    next a => exact (a.2 (e _ a.1 t)).elim
    next => exact le_rfl
  have g : H^2 ≤ n := by omega
  have b : 0 < n := by nlinarith
  rw [tail,tail,max_eq_right g,max_eq_right (by omega)]
  refine (term_bound h e _).2.trans ?_
  rw [Nat.cast_add_one]
  have a := mul_le_mul_of_nonneg_left (successive (show (0:ℝ)<n by positivity))
    (show 0 ≤ 2*(H:ℝ)^2 by positivity)
  simpa only [mul_sub,mul_one_div] using a

theorem range_bound (h : 2 ≤ H) (e : ∀ q : ℕ, q.Prime → q ≤ H^2 → q ∣ E)
    (n : ℕ) : ∑ i ∈ range n, term H E i ≤ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have a : term H E 0 = 0 := by simp [term,Nat.not_prime_zero]
    rw [a,add_zero]
    refine (sum_le_sum fun i _ => tail_step h e i).trans ?_
    rw [sum_range_sub',tail,max_eq_left (Nat.zero_le _),Nat.cast_pow]
    have p : (0:ℝ)<H := by exact_mod_cast (show 0 < H by omega)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ p.ne')]
    exact sub_le_self _ (by unfold tail; positivity)

def constant (H E : ℕ) := exp (-(∑' n, term H E n))

theorem constant_bounds (h : 2 ≤ H) (e : ∀ q : ℕ, q.Prime → q ≤ H^2 → q ∣ E) :
    exp (-2) ≤ constant H E ∧ constant H E ≤ 1 := by
  have t (n : ℕ) := (term_bound h e n).1
  exact ⟨exp_le_exp.mpr (neg_le_neg (tsum_le_of_sum_range_le t (range_bound h e))),
    exp_le_one_iff.mpr (neg_nonpos.mpr (tsum_nonneg t))⟩
end
end Explicit.Local
