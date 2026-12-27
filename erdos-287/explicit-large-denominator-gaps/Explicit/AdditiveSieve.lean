import Explicit.SieveParseval
import Explicit.Sampling
namespace Explicit.SieveBound
open Finset
noncomputable section
variable {ι : Type*} {I : Finset ι} {a : ι → ℝ} {R b : ℕ}

def mesh (R b : ℕ) := ((R:ℝ)^2+5*b)⁻¹

theorem freq_bound {n : ℕ} (h : n ≤ b) : ‖freq n‖ ≤ 7*b := by
  rw [freq,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_I,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have t : (n:ℝ) ≤ b := by exact_mod_cast h
  nlinarith [Real.pi_lt_d2,Nat.cast_nonneg (α := ℝ) n]

theorem additive (s : Separated I a (mesh R b)) (z : ℕ → ℂ) (S : Finset ℕ)
    (u : ∀ n ∈ S, n ≤ b) :
    ∑ i ∈ I, ‖trig S z (a i)‖^2 ≤ (4*(R:ℝ)^2+20*b) * ∑ n ∈ S, ‖z n‖^2 := by
  have t := s.energy (trig_cont S z) (trig_cont S (fun n => z n * freq n)) (trig_deriv S z)
  rw [parseval,parseval,mul_sum,mul_sum,← sum_add_distrib] at t
  refine t.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n v => ?_
  rw [norm_mul,mul_pow,mul_comm (‖z n‖^2) (‖freq n‖^2),← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have p := s.pos
  rw [mesh,inv_pos] at p
  rw [mesh,inv_inv,inv_mul_eq_div,← le_sub_iff_add_le',div_le_iff₀ p]
  refine (pow_le_pow_left₀ (norm_nonneg _) (freq_bound (u n v)) 2).trans ?_
  nlinarith [sq_nonneg ((R:ℝ)^2),mul_nonneg (sq_nonneg (R:ℝ)) (Nat.cast_nonneg (α := ℝ) b)]
end
end Explicit.SieveBound
