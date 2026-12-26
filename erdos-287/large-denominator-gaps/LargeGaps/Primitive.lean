import LargeGaps.Progression
import LargeGaps.Base
namespace LargeGaps
open Finset
variable {α : Type*}

theorem no_common {p k u : ℕ} (hp : p.Prime) (h : p ∣ k*u+1) : ¬p ∣ k := by
  intro hk
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hk u)).mpr h)

theorem roots_equal {p k a u : ℕ} (hp : p.Prime) (hk : p ∣ k*u+1) (ha : p ∣ a*u+1) :
    k ≡ a [MOD p] := by
  have hu : ¬p ∣ u := no_common hp (by rw [mul_comm];exact hk : p ∣ u*k+1)
  have eq := (Nat.modEq_zero_iff_dvd.mpr hk).trans (Nat.modEq_zero_iff_dvd.mpr ha).symm
  exact Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hu)
    (Nat.ModEq.add_right_cancel' 1 eq)

/-- The slope uses the product of the nonincident moduli. No coprimality
between a label and unrelated moduli is required. -/
theorem primitive {k I u : ℕ} (E : Finset α) (q a : α → ℕ)
    (integral : I ∣ k*u+1) (root : ∀ e ∈ E, q e ∣ a e*u+1)
    (apart : ∀ e ∈ E, ∀ p : ℕ, p.Prime → p ∣ q e → ¬k ≡ a e [MOD p]) :
    (k * ∏ e ∈ E, q e).Coprime ((k*u+1)/I) := by
  apply Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd ?_)
  · apply Nat.coprime_mul_iff_left.mpr
    constructor
    · exact Nat.coprime_of_dvd fun p hp h h' => no_common hp h' h
    · apply Nat.coprime_prod_left_iff.mpr
      intro e he
      exact Nat.coprime_of_dvd fun p hp h h' =>
        apart e he p hp h (roots_equal hp h' (h.trans (root e he)))
  · exact integral

theorem primitive_gap {p a k b G D : ℕ} (hp : p.Prime)
    (eq : b = a + G*D) (unit : ¬p ∣ G) (distinct : ¬p ∣ D)
    (e : k = b) : ¬k ≡ a [MOD p] := by
  subst k
  intro h
  rw [eq] at h
  have w := (Nat.modEq_iff_dvd' (Nat.le_add_right a (G*D))).mp h.symm
  rw [Nat.add_sub_cancel_left] at w
  exact (hp.dvd_mul.mp w).elim unit distinct
end LargeGaps
