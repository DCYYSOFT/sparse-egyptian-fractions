import Explicit.OffExpansion
namespace Explicit.Design
open Geometry Finset Real
noncomputable section
variable {k H p : ℕ} (D : Design k H p)

theorem phi_real (n : ℕ) : (n.totient:ℝ) =
    n * ∏ q ∈ n.primeFactors, (1-1/(q:ℝ)) := by
  have t := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa using t

theorem base_pos (a : Label k) : 0 < D.baseMod a :=
  Nat.mul_pos (D.S.slope_pos a) (Nat.zero_lt_of_lt D.range_c)

theorem base_factors (a : Label k) :
    (D.baseMod a).primeFactors = D.modulus.primeFactors := by
  ext q
  rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
  constructor
  · rintro ⟨t,u,_⟩
    exact ⟨t,(t.dvd_mul.mp u).elim (D.slope_support t a) id,(Nat.zero_lt_of_lt D.range_c).ne'⟩
  · rintro ⟨t,u,_⟩
    exact ⟨t,dvd_mul_of_dvd_right u _,(D.base_pos a).ne'⟩

theorem base_phi (a : Label k) :
    ((D.baseMod a).totient:ℝ) = D.S.slope a * (D.modulus.totient:ℝ) := by
  rw [phi_real,phi_real,D.base_factors,baseMod,Nat.cast_mul,mul_assoc]

theorem boost_phi : D.boost = (D.forbidden:ℝ)/D.forbidden.totient := by
  have h : (D.forbidden:ℝ) ≠ 0 := by exact_mod_cast D.forbidden_pos.ne'
  rw [phi_real,boost,prod_inv_distrib,div_eq_mul_inv,mul_inv_rev,mul_left_comm,
    mul_inv_cancel₀ h,mul_one]

def omitRatio (p : ℕ) : ℝ := p.totient / (p:ℝ)
theorem boost_adjust : D.boost * omitRatio p = (D.modulus:ℝ) / D.modulus.totient := by
  have u : 0 < p := Nat.pos_of_mul_pos_right D.forbidden_pos
  have v := Nat.totient_pos.mpr u
  have w := Nat.totient_pos.mpr (Nat.zero_lt_of_lt D.range_c)
  rw [D.boost_phi,forbidden,Nat.totient_mul D.coprime,omitRatio,Nat.cast_mul,Nat.cast_mul]
  field_simp
end
end Explicit.Design
