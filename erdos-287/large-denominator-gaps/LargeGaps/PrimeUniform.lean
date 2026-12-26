import LargeGaps.PrimeProbe
namespace LargeGaps
open Finset ArithmeticFunction Filter
open scoped SchwartzMap
noncomputable section

theorem powers_absorb :
    ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, 0 < R → R^100 ≤ X →
      (R:ℝ)^2*Real.sqrt X*Real.log X^2 ≤ X := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (small_log_pow 8 1)]
    with X h R rp hr
  rw [one_mul] at h
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  have r : (R:ℝ)^8 ≤ X := by exact_mod_cast (Nat.pow_le_pow_right rp (by decide : 8 ≤ 100)).trans hr
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul (Real.log X),show (4:ℕ)=2*2 by decide,
    pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right r (sq_nonneg _)) h
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

theorem prime_uniform (ψ : 𝓢(ℝ,ℂ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ {N s : ℕ} {I : Finset PrimitiveChar},
      WindowRange ψ N X → 0 < s → (s^16)^100 ≤ X →
      (∀ x ∈ I, x.q ≤ s^16) → (∀ x ∈ I, x.χ ≠ 1) →
      ∑ x ∈ I, ‖primeProbe ψ N X x‖ ≤ A*(X*logSize X*(s:ℝ)^15) := by
  obtain ⟨C,c,e⟩ := power_probe ψ
  obtain ⟨A,ap,t⟩ := uniform_mean ψ
  refine ⟨C+A,by positivity,?_⟩
  filter_upwards [t,powers_absorb] with X u f N s I h p r q ne
  have b (x : PrimitiveChar) (_ : x ∈ I) :
      ‖primeProbe ψ N X x‖ ≤ C*Real.sqrt X*Real.log X^2 +
        ‖probe ψ N X (logDerivAF vonMangoldt) x‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (e N X (h.pos.trans_le h.le) x) le_rfl)
  apply (sum_le_sum b).trans
  rw [sum_add_distrib,add_mul,sum_const,nsmul_eq_mul]
  apply add_le_add _ (u h p r q ne)
  have g : (I.card:ℝ) ≤ ((s^16:ℕ):ℝ)^2 := by exact_mod_cast PrimitiveChar.count q
  have big : (X:ℝ) ≤ X*logSize X*s^15 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (logSize_one X)).trans
      (le_mul_of_one_le_right (by have := logSize_one X; positivity)
        (one_le_pow₀ (by exact_mod_cast p)))
  apply (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ C*Real.sqrt X*Real.log X^2)).trans
  convert mul_le_mul_of_nonneg_left ((f _ (by positivity) r).trans big) c.le using 1
  ring
end
end LargeGaps
