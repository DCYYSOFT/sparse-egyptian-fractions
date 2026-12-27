import Explicit.MellinDiff
namespace Explicit.Distribution
open Real LargeGaps Finset DirichletCharacter
noncomputable section
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def prefixSum (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  ∑ k ∈ Icc 1 ⌊t⌋₊, χ (k:ZMod q)

omit [NeZero q] in
theorem prefix_meas (χ : DirichletCharacter ℂ q) : Measurable (prefixSum χ) :=
  (measurable_of_countable (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k:ZMod q))).comp
    (measurable_id.nat_floor)

theorem prefix_bound (u : χ ≠ 1) (t : ℝ) (_h : 1 < t) :
    ‖prefixSum χ t‖ ≤ 2*q := by
  rw [prefixSum,show Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ by ext;simp;omega]
  exact char_interval u _ _

theorem l_formula (u : χ ≠ 1) : Set.EqOn χ.LFunction
    (fun s => s * transform (prefixSum χ) s) half := by
  refine continue_half (fun s _ => χ.differentiableAt_LFunction s (.inr u))
    (fun _ h => differentiableAt_id.mul (transform_diff (prefix_meas χ) (prefix_bound u) h)) ?_
  intro s h
  rw [χ.LFunction_eq_LSeries h,LSeries_eq_mul_integral' _ zero_le_one h]
  · rfl
  · apply Asymptotics.isBigO_of_le
    intro n
    refine (norm_sum_le _ _).trans ?_
    simp
    exact (sum_le_sum (fun i _ => χ.norm_le_one _)).trans (by simp [Nat.card_Icc])

theorem l_disc (u : χ ≠ 1) {s : ℂ} (h : 1/8 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖*(16*q) := by
  rw [l_formula u h,norm_mul]
  exact mul_le_mul_of_nonneg_left ((transform_norm (prefix_bound u) h).trans
    (le_of_eq (by ring))) (norm_nonneg _)
end
end Explicit.Distribution
