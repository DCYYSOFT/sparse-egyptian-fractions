import LargeGaps.Rounding
namespace LargeGaps
open Finset
noncomputable section
variable {w B n : ℕ}

theorem factor_log (P : Finset (Above w)) (hn : 0 < n) :
    (∑ p ∈ P, if p.val ∣ n then Real.log p.val else 0) ≤ Real.log n := by
  rw [← sum_filter]
  let T := P.filter (fun p => p.val ∣ n)
  have pos (p : Above w) := p.property.1.pos
  have h : (T.image Subtype.val) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨q,m,rfl⟩ := mem_image.mp hp
    exact q.property.1.mem_primeFactors (mem_filter.mp m).2 hn.ne'
  have d := (prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd n)
  rw [prod_image (Subtype.val_injective.injOn)] at d
  have a : ∏ p ∈ T, p.val ≤ n := Nat.le_of_dvd hn d
  rw [← Real.log_prod (fun p _ => by exact_mod_cast (pos p).ne'),← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast prod_pos (s := T) (fun p _ => pos p))
    (Nat.cast_le.mpr a)

theorem factor_count (p : Above w) (le : p.val ≤ B) :
    B * (Real.log p.val / p.val) ≤
      ∑ n ∈ Ioc 0 (2*B), if p.val ∣ n then Real.log p.val else 0 := by
  have pos := p.property.1.pos
  have lg := Real.log_nonneg (show (1:ℝ) ≤ p.val by exact_mod_cast pos)
  have t := (abs_le.mp (count_residue pos (Nat.zero_le (2*B)) 0)).1
  simp only [Nat.modEq_zero_iff_dvd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,sub_zero] at t
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_div_left_comm]
  have z : 1 ≤ (B:ℝ)/p.val := (one_le_div (by positivity)).mpr (by exact_mod_cast le)
  rw [mul_comm (Real.log _)]
  apply mul_le_mul_of_nonneg_right _ lg
  rw [mul_div_assoc] at t
  linarith

theorem prime_harmonic (w : ℕ) (hb : 2 ≤ B) :
    ∑ p ∈ cutoff w B, Real.log p.val / p.val ≤ 4 * Real.log B := by
  have b : (2:ℝ) ≤ B := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ (show 0 < (B:ℝ) by positivity)
  rw [mul_sum]
  apply le_trans (sum_le_sum (fun p m => factor_count p
    (Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp m)))))
  rw [sum_comm]
  have t : Real.log (↑(2*B):ℝ) ≤ 2 * Real.log B := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) b]
  apply le_trans (sum_le_sum (fun n m => (factor_log (cutoff w B) (mem_Ioc.mp m).1).trans
    ((Real.log_le_log (by exact_mod_cast (mem_Ioc.mp m).1) (Nat.cast_le.mpr (mem_Ioc.mp m).2)).trans t)))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)
end
end LargeGaps
