import Erdos287.Harmonic
import Erdos287.Endpoint
import Erdos287.Five

namespace Erdos287.R9
open Finset

theorem rowEnd_le_exp (r : Row) : (rowEnd r : ℝ) ≤ threshold r * Real.exp 1 := by
  by_cases e : r = finalRow
  · subst r
    have eq : (threshold finalRow : ℝ) * Real.exp 1 =
        2 * Real.exp 1 * (116946569 : ℝ)^127 := by
      change ((2*116946569^127 : ℕ) : ℝ) * Real.exp 1 = _
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_right_comm _ _ _
    rw [rowEnd, ite_eq_left (rfl : finalRow = finalRow), endpoint_eq, eq]
    exact Nat.floor_le (by positivity)
  · simp only [rowEnd, ite_eq_right e, lowerEnd]
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    apply (Nat.floor_le (show 0 ≤ ((threshold r * 271828 : ℕ) : ℝ) / (100000 : ℝ) by positivity)).trans
    push_cast
    have := Real.exp_one_gt_d9
    have hh : (271828 : ℝ)/100000 ≤ Real.exp 1 := by linarith
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (threshold r))

theorem row_excludes (r : Row) (hr : r ∈ rows) (hq : r.1.Prime)
    (hp : (threshold r+1).Prime) (M : ℕ) (A : Finset ℕ)
    (small : 4137 < M) (hlo : threshold r < M) (hhi : M ≤ rowEnd r)
    (bounds : ∀ i ∈ A, 0 < i ∧ i ≤ M) (unit : ∑ i ∈ A, (1 : ℝ)/i = 1)
    (cross : ∀ t, t < M → (∃ i ∈ A, i ≤ t) → t ∈ A ∨ t+1 ∈ A) : False := by
  let t := threshold r
  have valid := List.all_eq_true.mp table_rows_valid r hr
  simp only [decide_eq_true_eq] at valid
  have qpos := hq.pos
  have bpos : 0 < r.1^r.2 := pow_pos qpos _
  have tpos : 0 < t := Nat.mul_pos (by decide : 0 < 2) bpos
  have hlim : (M : ℝ) ≤ t * Real.exp 1 := (Nat.cast_le.mpr hhi).trans (rowEnd_le_exp r)
  have u3 : M < 3*t := by
    have lt := mul_lt_mul_of_pos_left Real.exp_one_lt_three (by exact_mod_cast tpos : (0 : ℝ) < t)
    exact_mod_cast (show (M : ℝ) < 3*(t : ℝ) by linarith)
  have touches := touches_left A tpos hlo hlim (fun i hi => (bounds i hi).2) unit
  have miss := omit_multiple hq valid.2.1 valid.2.2 A (fun i hi => (bounds i hi).1)
    (fun i hi => by have := (bounds i hi).2; dsimp [t, threshold] at u3; omega) unit
  have big : 137 < t+1 := by omega
  have miss' := omit_multiple (r := 1) hp (by decide) (Or.inl big) A
    (fun i hi => (bounds i hi).1) (fun i hi => by have := (bounds i hi).2; simp only [pow_one]; omega) unit
  rcases cross t hlo touches with h | h
  · exact miss.2 (by simpa [t,threshold,Nat.mul_comm] using h)
  · exact miss'.1 (by simpa only [pow_one,Nat.mul_one] using h)

end Erdos287.R9
