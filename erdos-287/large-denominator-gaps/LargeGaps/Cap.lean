import LargeGaps.Subpower
import Mathlib.Tactic.Positivity
namespace LargeGaps
open Filter

theorem cap {η : ℝ} (he : 0 < η) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T:ℝ) ≤ (N:ℝ)^η ∧
     ∀ n : ℕ, n ≤ N^k → n.divisors.card ≤ T := by
  let ε := η/(2*((k:ℝ)+1))
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hc,hh⟩ := divisor_subpower ep
  have lim := (tendsto_rpow_atTop (by positivity : (0:ℝ) < η/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lim.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with N hN nx
  change C ≤ (N:ℝ)^(η/2) at hN
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast nx
  have p : 0 < (N:ℝ) := by linarith
  refine ⟨⌊(N:ℝ)^η⌋₊, Nat.floor_le (by positivity),?_⟩
  intro n hn
  by_cases e : n = 0
  · simp [e]
  apply Nat.le_floor
  apply (hh n (Nat.pos_of_ne_zero e)).trans
  have x := Real.rpow_le_rpow (Nat.cast_nonneg n)
    (show (n:ℝ) ≤ (N:ℝ)^k by exact_mod_cast hn) ep.le
  apply (mul_le_mul hN x (by positivity) (by positivity)).trans
  rw [← Real.rpow_natCast_mul p.le,← Real.rpow_add p]
  apply Real.rpow_le_rpow_of_exponent_le np
  unfold ε
  field_simp
  linarith
end LargeGaps
