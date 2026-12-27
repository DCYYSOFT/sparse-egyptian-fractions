import Explicit.BaseTotient
namespace Explicit.Design
open Geometry Finset Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)

include D in
theorem omit_bound (l : 1940400 ≤ log H) : |omitRatio p - 1| ≤ 1/10^20 := by
  by_cases m : p = 1
  · simp [m,omitRatio]
  have h := D.excluded m
  have t : (10:ℝ)^10 ≤ H := by
    have g : (0:ℝ) < H := by exact_mod_cast D.dim_pos
    rw [← log_le_log_iff (by positivity) g,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have v : (10:ℝ)^20 ≤ p := by
    calc
      _ = ((10:ℝ)^10)^2 := by ring
      _ ≤ (H:ℝ)^2 := by gcongr
      _ ≤ p := by exact_mod_cast h.2.le
  have a : (0:ℝ) < p := by exact_mod_cast h.1.pos
  rw [omitRatio,Nat.totient_prime h.1,Nat.cast_sub h.1.one_le,Nat.cast_one,
    sub_div,div_self a.ne',sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) v

def primeFactor (a : Label k) (N : ℕ) :=
  D.S.slope a * (D.width*N) / (D.baseMod a).totient

theorem prime_scale (a : Label k) (m : onset H ≤ M) :
    let L := log (scale M)
    D.primeFactor a (scale M) * D.multiplierAt (H-1) L⁻¹ =
      omitRatio p * (L * D.Z (scale M)) := by
  intro L
  have s := D.S.slope_pos a
  have u : 0 < D.modulus := Nat.zero_lt_of_lt D.range_c
  have v := Nat.totient_pos.mpr u
  have w : 0 < L := D.log_pos_scale m
  have z (x : ℝ) : x^H = x^(H-1)*x := by rw [← pow_succ,Nat.sub_add_cancel D.dim_pos]
  rw [primeFactor,D.base_phi,multiplierAt,Z,inv_pow,z D.boost,z L]
  have f : omitRatio p * D.boost * D.modulus.totient = D.modulus := by
    rw [mul_comm _ D.boost,D.boost_adjust,div_mul_cancel₀ _ (by positivity)]
  field_simp
  linear_combination (D.width * (scale M:ℝ) * Local.constant H D.forbidden * D.boost^(H-1)) * -f
end
end Explicit.Design
