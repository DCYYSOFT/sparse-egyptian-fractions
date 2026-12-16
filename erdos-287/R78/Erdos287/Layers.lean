import Erdos287.SmallLayers
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Erdos287.R9
open Finset

/-- The low denominators have a common multiple still missing the chosen
prime power. This also applies when the low set is empty (lcm = 1). -/
theorem low_common {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (L : Finset ℕ)
    (hpos : ∀ i ∈ L, i ≠ 0) (hl : ∀ i ∈ L, ¬ p^r ∣ i) :
    ¬ p^r ∣ L.lcm id := by
  have nz : L.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hpos
  rw [hp.pow_dvd_iff_le_factorization nz, Finset.factorization_lcm (f := id) hpos p, not_le]
  exact lt_of_le_of_lt (Finset.sup_le (a := r-1) (fun i hi => by
    have := hl i hi
    rw [hp.pow_dvd_iff_le_factorization (hpos i hi)] at this
    change i.factorization p ≤ r-1
    omega)) (by omega)

/-- Clearing the low part of a unit sum forces p to divide the scaled
high part W. The scale C may be any integer for which W is integral. -/
theorem layer_divides {p r C W : ℕ} (hp : p.Prime) (hr : 0 < r)
    (A : Finset ℕ) (ha : ∀ i ∈ A, i ≠ 0)
    (unit : ∑ i ∈ A, (1 : ℝ)/i = 1)
    (hw : ((p^r*C : ℕ) : ℝ) * (∑ i ∈ A.filter (p^r ∣ ·), (1 : ℝ)/i) = W) :
    p ∣ W := by
  let L := A.filter (fun i => ¬p^r ∣ i)
  let D := L.lcm id
  let K := ∑ i ∈ L, D/i
  have hn : ∀ i ∈ L, i ≠ 0 := fun i hi => ha i (mem_filter.mp hi).1
  have hd := low_common hp hr L hn (fun _ hi => (mem_filter.mp hi).2)
  have hk : (K : ℝ) = D * ∑ i ∈ L, (1 : ℝ)/i := by
    simp only [K, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_div (show i ∣ D from Finset.dvd_lcm hi) (by exact_mod_cast hn i hi)]
    ring
  have split : (∑ i ∈ A.filter (p^r ∣ ·), (1 : ℝ)/i) + (∑ i ∈ L, (1 : ℝ)/i) = 1 :=
    (sum_filter_add_sum_filter_not ..).trans unit
  have eq : W*D + (p^r*C)*K = (p^r*C)*D := by
    apply Nat.cast_injective (R := ℝ)
    push_cast only [Nat.cast_add,Nat.cast_mul]
    rw [← hw, hk, Nat.cast_mul]
    linear_combination ((p^r : ℕ) : ℝ) * C * D * split
  by_contra hv
  have cop := (hp.coprime_iff_not_dvd.mpr hv).pow_left r
  apply hd
  apply cop.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (show p^r ∣ p^r*C*K by simp [mul_assoc])).mpr
  rw [eq]
  simp [mul_assoc]

end Erdos287.R9
