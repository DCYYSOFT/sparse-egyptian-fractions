import Explicit.DivisorCharge
namespace Explicit.Distribution
open LargeGaps Finset Real
noncomputable section
variable {r Q H : ℕ}

theorem multiple_cost (J : ℕ) (hr : 0 < r) (S : Finset ℕ)
    (s : ∀ n ∈ S, n ∈ Icc 1 Q) :
    (∑ n ∈ S, if r ∣ n then charge J n else 0) ≤
      charge J r * (1+log Q)^(J+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_moment Q J) (charge_nn _ _))
  rw [← sum_filter,mul_sum]
  apply sum_le_sum_of_injOn (fun n => n/r)
  · intro n h m t e
    have a := Nat.mul_div_cancel' (mem_filter.mp h).2
    rw [show n/r = m/r from e,Nat.mul_div_cancel' (mem_filter.mp t).2] at a
    exact a.symm
  · intro y t
    obtain ⟨n,h,rfl⟩ := mem_image.mp t
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_Icc.mp (s n a)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd u b) hr,(Nat.div_le_self _ _).trans v⟩
  · intro n h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have u := (mem_Icc.mp (s n a)).1
    have w := charge_mul J hr (Nat.div_pos (Nat.le_of_dvd u b) hr)
    rw [Nat.mul_div_cancel' b] at w
    exact w
  · intro i _ _
    exact mul_nonneg (charge_nn J r) (charge_nn J i)

theorem level_cost {F : ℕ} (h : 1 ≤ H) (hf : 0 < F) (hr : 0 < r)
    (S : Finset ℕ) (s : ∀ n ∈ S, F*n ∈ Icc 1 Q) :
    (∑ q ∈ S, Design.copies H q * ((F*q).totient:ℝ)⁻¹ * (if r ∣ F*q then (1:ℝ) else 0)) ≤
      charge (8*H-1) r * (1+log Q)^(8*H) := by
  have t := multiple_cost (8*H-1) hr (S.image (F*·)) (Q := Q) (by
    intro y b
    obtain ⟨n,u,rfl⟩ := mem_image.mp b
    exact s n u)
  rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hf e),
    Nat.sub_add_cancel (by omega : 1 ≤ 8*H)] at t
  refine le_trans (sum_le_sum ?_) t
  intro q m
  split
  · rw [mul_one]
    exact charge_limit (dvd_mul_left q F) (mem_Icc.mp (s q m)).1 h
  · rw [mul_zero]
end
end Explicit.Distribution
