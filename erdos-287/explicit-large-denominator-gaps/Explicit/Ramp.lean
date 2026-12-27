import Explicit.Bump
import Explicit.Weight
namespace Explicit.Mark
open Real intervalIntegral Smoothing
noncomputable section
def eps : ℝ := 1/10^24
def mix (n : ℕ) (s : ℝ) := bump (s-eps) (eps/2) n
def ramp (n : ℕ) (s x : ℝ) :=
  ∫ t in s-eps..s, mix n s t * max (1-x/t) 0
def sieve (j N F : ℕ) (s : ℝ) :=
  ∑ d ∈ F.divisors, (ArithmeticFunction.moebius d:ℝ) * ramp j s (coord N d)

theorem eps_pos : 0 < eps := by unfold eps;norm_num
theorem ramp_zero {j : ℕ} (p : 0 < j) (s : ℝ) : ramp j s 0 = 1 := by
  have t := bump_integral p (half_pos eps_pos) (s-eps)
  rw [show s-eps+2*(eps/2) = s by ring] at t
  simpa [ramp,mix] using t

theorem ramp_empty {j : ℕ} {s x : ℝ} (u : eps < s) (v : s ≤ x) :
    ramp j s x = 0 := by
  unfold ramp
  have e : (∫ t in s-eps..s, mix j s t * max (1-x/t) 0) = ∫ _ in s-eps..s, (0:ℝ) := by
    apply integral_congr
    rw [Set.uIcc_of_le (by linarith [eps_pos])]
    intro t m
    have g : 1 ≤ x/t := (one_le_div (by linarith [m.1])).mpr (m.2.trans v)
    simp only [max_eq_right (sub_nonpos.mpr g),mul_zero]
  simp [e]

theorem prime_value {j N F : ℕ} (p : 0 < j) (q : F.Prime) {s : ℝ}
    (u : eps < s) (v : s ≤ coord N F) : sieve j N F s = 1 := by
  rw [sieve,q.divisors,Finset.sum_insert (by simp [q.ne_one.symm]),Finset.sum_singleton,
    ramp_empty u v,ArithmeticFunction.moebius_apply_one]
  simp [coord,ramp_zero p]
end
end Explicit.Mark
