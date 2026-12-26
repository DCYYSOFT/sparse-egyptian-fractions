import LargeGaps.ProbeIdentity
import LargeGaps.FixedProbe
namespace LargeGaps
open Finset Filter
open scoped Topology SchwartzMap
noncomputable section

theorem log_scale_size {D : ℕ} (p : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ↑(D*N) * logSize (D*N) ≤ (2*D:ℝ)*(N*Real.log N) := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [l.eventually (eventually_ge_atTop (logSize D)),eventually_gt_atTop 0] with N a n
  change logSize D ≤ Real.log N at a
  have u : logSize (D*N) ≤ 2*Real.log N := by
    unfold logSize at *
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    linarith
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ D*N)).trans (le_of_eq (by ring))

theorem probe_budget (ψ : 𝓢(ℝ,ℂ)) {D : ℕ} (p : 0 < D)
    (w : ∀ᶠ N : ℕ in atTop, WindowRange ψ N (D*N))
    {B K ε : ℝ} (hb : 1 ≤ B) (k : 0 < K) (ep : 0 < ε) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ F : PrimitiveChar → ℂ,
      (∀ x, ‖F x‖ ≤ charCost B x * ((Real.log N)⁻¹^d * K)) →
      ‖∑ x ∈ charList (D*N), F x * primeProbe ψ N (D*N) x‖ * Real.log N ^ d ≤
        ε*(N*Real.log N) := by
  let η := ε/(K*(2*D))
  have pe : 0 < η := by unfold η; positivity
  filter_upwards [weighted_characters ψ _ w hb pe,log_scale_size p,
    eventually_gt_atTop 1] with N a l n F t
  have u := a (charList (D*N)) (fun x m => (charList_mem x).mp m)
  have r := Real.log_pos (by exact_mod_cast n : (1:ℝ) < N)
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
  rw [sum_mul]
  apply le_trans _ (show K * (∑ x ∈ charList (D*N), charCost B x * ‖primeProbe ψ N (D*N) x‖) ≤
      ε * (N*Real.log N) by
    apply le_trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left l pe.le)) k.le)
    unfold η
    exact le_of_eq (by field_simp))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (t x) (norm_nonneg _)) (by positivity))
  rw [inv_pow]
  exact le_of_eq (by field_simp)
end
end LargeGaps
