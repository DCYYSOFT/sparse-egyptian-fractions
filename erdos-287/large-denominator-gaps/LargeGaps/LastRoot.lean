import LargeGaps.Route
namespace LargeGaps
open Finset
noncomputable section
variable {A R B d y n T : ℕ}

theorem final_class (dp : 0 < d) (co : d.Coprime (A*R)) (B y : ℕ) :
    ∃ x : ℕ, ∀ n, (n ≡ y [MOD R] ∧ d ∣ A*n+B) ↔ n ≡ x [MOD R*d] := by
  obtain ⟨da,dr⟩ := Nat.coprime_mul_iff_right.mp co
  obtain ⟨u,h⟩ := local_root dp.ne' da.symm
  have a : d ∣ A*(u*B)+B := by
    rw [show A*(u*B)+B=(A*u+1)*B by ring]
    exact dvd_mul_of_dvd_left h _
  let x := Nat.chineseRemainder dr.symm y (u*B)
  refine ⟨x.val,?_⟩
  intro n
  rw [← Nat.modEq_and_modEq_iff_modEq_mul dr.symm]
  apply and_congr ⟨fun e => e.trans x.property.1.symm,fun e => e.trans x.property.1⟩
  constructor
  · intro e
    have t := (Nat.modEq_zero_iff_dvd.mpr e).trans (Nat.modEq_zero_iff_dvd.mpr a).symm
    exact (Nat.ModEq.cancel_left_of_coprime da (Nat.ModEq.add_right_cancel' _ t)).trans
      x.property.2.symm
  · intro e
    exact Nat.modEq_zero_iff_dvd.mp ((((e.trans x.property.2).mul_left A).add_right B).trans
      (Nat.modEq_zero_iff_dvd.mpr a))

theorem final_unit (unit : (A*y+B).Coprime (A*R))
    (e : n ≡ y [MOD R]) (m : d ∣ A*n+B) : d.Coprime (A*R) := by
  have h := (e.mul_left' A).add_right B
  apply Nat.coprime_of_dvd
  intro p hp u v
  have z := (h.of_dvd v).symm.trans (Nat.modEq_zero_iff_dvd.mpr (u.trans m))
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.modEq_zero_iff_dvd.mp z) v unit

theorem final_cycle (unit : (A*y+B).Coprime (A*R)) (rp : 0 < R) (dp : 0 < d)
    (period : R*d ∣ T) :
    (((Ioc 0 T).filter (fun n => n ≡ y [MOD R] ∧ d ∣ A*n+B)).card:ℝ) =
      if d.Coprime (A*R) then T/((R:ℝ)*d) else 0 := by
  split
  · rename_i co
    obtain ⟨x,hx⟩ := final_class dp co B y
    simp_rw [hx]
    rw [cycle_count _ (Nat.mul_pos rp dp) period,Nat.cast_mul]
  · rename_i bad
    have z (n : ℕ) : ¬(n ≡ y [MOD R] ∧ d ∣ A*n+B) :=
      fun h => bad (final_unit unit h.1 h.2)
    simp [z]
end
end LargeGaps
