import LargeGaps.TrivialAP
namespace LargeGaps.Design
open Filter Finset
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

def capError (K : ℝ) (N q : ℕ) :=
  K*N*(1+Real.log N) * (2:ℝ)^q.primeFactors.card / q

theorem theta_cap (i : Fin h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N → ∀ x,
    |residueTheta L i a b N (modulus D.w*q) x -
      (b-a)*N/(modulus D.w).totient * (q.totient:ℝ)⁻¹| ≤ capError K N q := by
  have p := sub_pos.mpr D.room
  let K := (b-a+2)*2
  have pk : 0 < K := by unfold K; positivity
  refine ⟨K,pk.le,?_⟩
  filter_upwards [D.count_theta i,eventually_gt_atTop 1] with N hN hn q hq le x
  have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have u := hN q hq le x
  have z : 1 ≤ (2:ℝ)^q.primeFactors.card := one_le_pow₀ (by norm_num)
  have t : (1:ℝ) ≤ (modulus D.w).totient := by exact_mod_cast Nat.totient_pos.mpr (modulus_pos _)
  have v : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have B : (b-a)*N/(modulus D.w).totient * (q.totient:ℝ)⁻¹ ≤ capError K N q := by
    calc
      _ ≤ (b-a)*N * ((2:ℝ)^q.primeFactors.card / q) := by
        apply mul_le_mul (div_le_self (by positivity) t) _ (by positivity) (by positivity)
        rw [← one_div,div_le_div_iff₀ v (by positivity),one_mul,mul_comm]
        exact totient_lower_real hq
      _ ≤ capError K N q := by
        rw [capError,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_right (by unfold K; linarith : b-a ≤ K)
          (Nat.cast_nonneg N)).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [abs_le]
  refine ⟨by linarith [u.1],?_⟩
  apply (sub_le_self _ (by positivity)).trans
  apply u.2.trans
  rw [capError,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) z)
  unfold K
  nlinarith [show 0 ≤ (b-a+2)*N by positivity]
end
end LargeGaps.Design
