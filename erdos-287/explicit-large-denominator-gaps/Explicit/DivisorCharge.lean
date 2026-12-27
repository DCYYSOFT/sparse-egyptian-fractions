import Explicit.PrimeProgression
import LargeGaps.WeightedBV
namespace Explicit.Distribution
open LargeGaps Finset Real
noncomputable section
variable {r m n H : ℕ}

def charge (J n : ℕ) := ((J:ℝ)+1)^n.primeFactors.card / n
theorem charge_nn (J n : ℕ) : 0 ≤ charge J n := by unfold charge; positivity

theorem phi_cost (n : ℕ) :
    (n.totient:ℝ)⁻¹ ≤ (2:ℝ)^n.primeFactors.card / n := by
  by_cases e : n = 0
  · simp [e]
  have t : (0:ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero e))
  rw [← one_div,div_le_div_iff₀ t (by positivity),one_mul,Design.phi_real,mul_left_comm]
  apply le_mul_of_one_le_right (by positivity)
  rw [← prod_const,← prod_mul_distrib]
  apply one_le_prod₀
  intro q u
  have w : (2:ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors u).two_le
  have a := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) w
  linarith

theorem charge_mul (J : ℕ) (hr : 0 < r) (hm : 0 < m) :
    charge J (r*m) ≤ charge J r * charge J m := by
  rw [charge,charge,charge,div_mul_div_comm,← pow_add,Nat.cast_mul,
    Nat.primeFactors_mul hr.ne' hm.ne']
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by simp) (card_union_le _ _)) (by positivity)

theorem charge_limit {q : ℕ} (t : q ∣ n) (v : 0 < n) (h : 1 ≤ H) :
    Design.copies H q * (n.totient:ℝ)⁻¹ ≤ charge (8*H-1) n := by
  have a : (1:ℝ) ≤ H := by exact_mod_cast h
  have z : ((↑(8*H-1):ℝ)+1) = 8*H := by rw [Nat.cast_sub (by omega)];push_cast;ring
  unfold Design.copies charge
  rw [z]
  refine le_trans (mul_le_mul_of_nonneg_left (phi_cost n) (by positivity)) ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have b := card_le_card (Nat.primeFactors_mono t v.ne')
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H*3+1) b)
    (by positivity : 0 ≤ (2:ℝ)^n.primeFactors.card)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _
end
end Explicit.Distribution
