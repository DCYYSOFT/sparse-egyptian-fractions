import LargeGaps.Trim
namespace LargeGaps
open Finset
open scoped Classical
noncomputable section
variable {q T w : ℕ} {ι : Type*}

theorem cycle_count (x : ℕ) (hq : 0 < q) (d : q ∣ T) :
    (((Ioc 0 T).filter (fun n => n ≡ x [MOD q])).card:ℝ) = T/q := by
  obtain ⟨m,rfl⟩ := d
  have e := Nat.Ioc_filter_modEq_card 0 (q*m) hq x
  have eq : ((↑(q*m):ℚ)-x)/q = ((0:ℕ)- (x:ℚ))/q + (m:ℤ) := by
    push_cast
    field_simp
    ring
  rw [eq,Int.floor_add_intCast,add_sub_cancel_left,max_eq_left (by positivity)] at e
  have h : ((Ioc 0 (q*m)).filter (fun n => n ≡ x [MOD q])).card = m := by exact_mod_cast e
  rw [h,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem joint_in_blanket (S : Finset (Above w)) (f : S → Pick ι) :
    jointMod (underlying S) f ∣ blanket S := by
  have t := prod_dvd_prod_of_subset (active f) univ (underlying S) (subset_univ _)
  rw [show (∏ p : S, underlying S p) = blanket S from by
    unfold underlying blanket; exact prod_attach S (fun p => p.val)] at t
  exact t

namespace Lines
variable {L : Lines ι} {c : ℕ}
theorem Screen.cycle_event (sc : L.Screen w c) (S : Finset (Above w))
    (period : modulus w * blanket S ∣ T) (f : S → Pick ι) :
    (((Ioc 0 T).filter (fun n => n ≡ c [MOD modulus w] ∧ hits (L.eval n) S f)).card:ℝ) =
      T/modulus w * (jointMod (underlying S) f:ℝ)⁻¹ := by
  classical
  obtain ⟨x,hx⟩ := sc.full_class f
  simp_rw [hx]
  rw [cycle_count _ (Nat.mul_pos (modulus_pos _) (joint_pos (underlying_prime S) f))
    ((Nat.mul_dvd_mul_left _ (joint_in_blanket S f)).trans period),Nat.cast_mul,← div_div,
    div_eq_mul_inv _ (jointMod (underlying S) f:ℝ)]
end Lines
end
end LargeGaps
