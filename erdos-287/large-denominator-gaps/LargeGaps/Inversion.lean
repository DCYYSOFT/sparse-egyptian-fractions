import Mathlib.NumberTheory.ArithmeticFunction.Moebius
namespace LargeGaps
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem invertLcm {R : Type*} [CommRing R] (F : ℕ → R)
    {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) :
    (∑ g ∈ (a.gcd b).divisors, ∑ t ∈ ((a/g).gcd (b/g)).divisors,
      (μ t : R) * F (g*t^2*(a/(g*t))*(b/(g*t)))) = F (a.lcm b) := by
  let D := a.gcd b
  have dp : 0 < D := Nat.gcd_pos_of_pos_left b ha
  have inner (g : ℕ) (h : g ∈ D.divisors) :
      (∑ t ∈ ((a/g).gcd (b/g)).divisors,
        (μ t : R) * F (g*t^2*(a/(g*t))*(b/(g*t)))) =
      if g = D then F (a.lcm b) else 0 := by
    have gd := Nat.dvd_of_mem_divisors h
    have gp := Nat.pos_of_mem_divisors h
    have ga := gd.trans (Nat.gcd_dvd_left a b)
    have gb := gd.trans (Nat.gcd_dvd_right a b)
    rw [Nat.gcd_div ga gb]
    have eq (t) (ht : t ∈ (D/g).divisors) :
        g*t^2*(a/(g*t))*(b/(g*t)) = a*b/g := by
      have td := Nat.mul_dvd_of_dvd_div gd (Nat.dvd_of_mem_divisors ht)
      apply Nat.eq_div_of_mul_eq_right gp.ne'
      calc
        _ = (g*t*(a/(g*t)))*(g*t*(b/(g*t))) := by ring
        _ = a*b := by rw [Nat.mul_div_cancel' (td.trans (Nat.gcd_dvd_left a b)),
          Nat.mul_div_cancel' (td.trans (Nat.gcd_dvd_right a b))]
    change (∑ t ∈ (D/g).divisors, _) = _
    rw [sum_congr rfl (fun t ht => congrArg (fun n => (μ t : R) * F n) (eq t ht)), ← sum_mul]
    have mu : ∑ t ∈ (D/g).divisors, (μ t : R) = if D/g = 1 then 1 else 0 := by
      simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply] using
        congrArg (fun f : ArithmeticFunction R => f (D/g)) (coe_moebius_mul_coe_zeta (R := R))
    rw [mu]
    by_cases e : g = D
    · subst g
      have l : a*b/D = a.lcm b := by
        rw [← Nat.gcd_mul_lcm, Nat.mul_div_cancel_left _ dp]
      simp [Nat.div_self dp,l]
    · have ne : D/g ≠ 1 := fun v => e (by simpa [v] using Nat.mul_div_cancel' gd)
      simp [e,ne]
  rw [sum_congr rfl inner]
  simp [D,Nat.mem_divisors,dp.ne']
end LargeGaps
