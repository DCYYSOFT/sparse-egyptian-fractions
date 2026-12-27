import Explicit.LongResidue
namespace Explicit.Design
open Geometry LargeGaps Real Finset
open scoped Classical
open Explicit.Oscillation
noncomputable section
variable {k H p q B N m d : ℕ} (D : Design k H p) (e : Order k H 2) (i : Fin 2)
variable (f : D.PathIndex B q)
def longTop (N : ℕ) := ⌊(N:ℝ)^Explicit.Oscillation.reach⌋₊

theorem path_period (n : 1 ≤ N) (v : q = 1 ∨ q.Prime)
    (c : (D.pathJoint f:ℝ) ≤ (N:ℝ)^(2*delta))
    (hm : m ∈ D.routesLong e i f (longTop N)) (hd : d ∈ Icc 1 (longTop N^2)) :
    D.pathBase f*m*d ∣ D.longPeriod q N := by
  have qp : 0 < q := v.elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos
  have y : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have t : D.pathJoint f ≤ N := by
    exact_mod_cast c.trans ((rpow_le_rpow_of_exponent_le y
      (by norm_num [delta] : 2*delta ≤ 1)).trans_eq (rpow_one _))
  have u : longTop N ≤ N := by
    apply Nat.floor_le_of_le
    exact (rpow_le_rpow_of_exponent_le y reach_lt.le).trans_eq (rpow_one _)
  obtain ⟨mp,me⟩ := mem_Icc.mp (mem_filter.mp hm).1
  obtain ⟨dp,de⟩ := mem_Icc.mp hd
  rw [pathBase,show D.modulus*(D.pathJoint f*q)*m*d = D.modulus*(D.pathJoint f*(m*d)*q) by ring]
  apply D.long_period_dvd qp (Nat.mul_pos (joint_pos (underlying_prime _) f) (Nat.mul_pos mp dp))
  have l := Nat.pow_le_pow_left u 2
  exact (Nat.mul_le_mul t (Nat.mul_le_mul (me.trans l) (de.trans l))).trans
    (by rw [show N*(N^2*N^2) = N^5 by ring]; exact Nat.pow_le_pow_right n (by decide))
end
end Explicit.Design
