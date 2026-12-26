import Mathlib.NumberTheory.LSeries.WeakPNT
namespace LargeGaps
open ArithmeticFunction Filter Chebyshev Finset
open scoped Topology ArithmeticFunction.vonMangoldt
noncomputable section

def thetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊ with p ≡ a [MOD q] ∧ p.Prime, Real.log p

def psiAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n

theorem prime_power_error (q a : ℕ) (x : ℝ) :
    0 ≤ psiAP q a x - thetaAP q a x ∧
    psiAP q a x - thetaAP q a x ≤ psi x - theta x := by
  let S := Icc 0 ⌊x⌋₊
  let T := S.filter fun n => n ≡ a [MOD q]
  have split (R : Finset ℕ) :
      (∑ n ∈ R, ArithmeticFunction.vonMangoldt n) - (∑ p ∈ R with p.Prime, Real.log p) =
        ∑ n ∈ R with ¬n.Prime, ArithmeticFunction.vonMangoldt n := by
    have e : (∑ n ∈ R with n.Prime, ArithmeticFunction.vonMangoldt n) = ∑ p ∈ R with p.Prime, Real.log p :=
      sum_congr rfl fun _ h => vonMangoldt_apply_prime (mem_filter.mp h).2
    rw [← e]
    exact sub_eq_of_eq_add' (sum_filter_add_sum_filter_not R Nat.Prime _).symm
  have e : thetaAP q a x = ∑ p ∈ T with p.Prime, Real.log p := by
    unfold thetaAP T S
    rw [filter_filter]
  rw [e,psi_eq_sum_Icc,theta_eq_sum_Icc]
  change 0 ≤ (∑ n ∈ T, ArithmeticFunction.vonMangoldt n) - _ ∧ (∑ n ∈ T, ArithmeticFunction.vonMangoldt n) - _ ≤ _
  rw [split T,split S]
  refine ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg,?_⟩
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun _ _ _ => vonMangoldt_nonneg)

theorem fixed_theta {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ => thetaAP q a x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have h : Tendsto (fun x => (psiAP q a x - thetaAP q a x)/x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact div_nonneg (prime_power_error q a x).1 hx
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact div_le_div_of_nonneg_right (prime_power_error q a x).2 hx
  have h' : Tendsto (fun x => psiAP q a x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) :=
    vonMangoldt.tendsto_sum_modEq_div_atTop ha
  simpa only [sub_zero] using (h'.sub h).congr' (show
    (fun x => psiAP q a x/x - (psiAP q a x-thetaAP q a x)/x) =ᶠ[atTop]
      fun x => thetaAP q a x/x from Eventually.of_forall fun x => by ring)

theorem fixed_endpoint {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {b : ℝ} (hb : 0 < b) (v : ℝ) :
    Tendsto (fun N : ℕ => thetaAP q a (b*N+v) / N) atTop (𝓝 (b / (q.totient : ℝ))) := by
  have natLim : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ep : Tendsto (fun N : ℕ => b*(N:ℝ)+v) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (natLim.const_mul_atTop hb)
  have ratio : Tendsto (fun N : ℕ => (b*(N:ℝ)+v)/N) atTop (𝓝 b) := by
    have small : Tendsto (fun N : ℕ => v/(N:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop natLim
    have h := small.const_add b
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    have nz : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have ans := ratio.mul ((fixed_theta ha).comp ep)
  rw [← div_eq_mul_inv] at ans
  apply ans.congr'
  filter_upwards [ep.eventually (eventually_gt_atTop 0)] with N hx
  change 0 < b*(N:ℝ)+v at hx
  dsimp
  field_simp

theorem fixed_interval {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (v w : ℝ) :
    Tendsto (fun N : ℕ => (thetaAP q a (c*N+w) - thetaAP q a (b*N+v)) / N)
      atTop (𝓝 ((c-b) / (q.totient : ℝ))) := by
  simpa only [sub_div] using (fixed_endpoint ha hc w).sub (fixed_endpoint ha hb v)
end
end LargeGaps
