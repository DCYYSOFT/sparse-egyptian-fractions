import Explicit.Radical
namespace Explicit.Geometry.Placement
open Finset
variable {k H K p r : ℕ} (S : Placement k K)
def points := Sieve.used univ S.v
def modulus (H : ℕ) := Q H S.points

theorem no_collision (hp : p.Prime) (h : ¬p ∣ S.modulus H) {a b : ℕ} (u : a ∈ S.points)
    (v : b ∈ S.points) (g : a ≡ b [MOD p]) : a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact (h (Q_diff hp v u l g.symm)).elim
  · exact l
  · exact (h (Q_diff hp u v l g)).elim

theorem prime_to_total (hp : p.Prime) (h : ¬p ∣ S.modulus H) :
    p.Coprime (globalProduct S.D) := by
  refine Nat.coprime_prod_right_iff.mpr fun e _ => hp.coprime_iff_not_dvd.mpr ?_
  intro m
  exact (S.descending e).ne' (S.no_collision hp h (Sieve.point_mem _) (Sieve.point_mem _)
    ((S.same_residue e).of_dvd m))

theorem prime_to_slope (hp : p.Prime) (h : ¬p ∣ S.modulus H) (a : Label k) :
    p.Coprime (S.slope a) := by
  have v : p.Coprime (S.v a) := hp.coprime_iff_not_dvd.mpr fun m =>
    (S.bounds a).1.ne' (S.no_collision hp h (Sieve.point_mem _) (mem_insert_self _ _)
      (Nat.modEq_zero_iff_dvd.mpr m))
  apply Nat.Coprime.of_dvd_right (dvd_mul_right (S.slope a) (localProduct S.D a))
  rw [S.slope_spec]
  exact v.mul_right (S.prime_to_total hp h)

theorem lift_zero (h : S.compatible r) {n : ℕ} {a : Label k}
    (m : p ∣ S.slope a*n + S.value r a) :
    p ∣ S.v a*(globalProduct S.D*n+r)+1 := by
  have w := dvd_mul_of_dvd_right m (localProduct S.D a)
  rw [mul_add,← mul_assoc,mul_comm _ (S.slope a),S.slope_spec,S.value_spec h] at w
  convert w using 1
  ring

theorem unique_root (hp : p.Prime) (h : ¬p ∣ S.modulus H) (u : S.compatible r)
    {n : ℕ} {a b : Label k} (v : p ∣ S.slope a*n+S.value r a)
    (w : p ∣ S.slope b*n+S.value r b) : a = b := by
  have t := S.lift_zero u v
  have z := S.lift_zero u w
  apply S.inj
  exact S.no_collision hp h (Sieve.point_mem _) (Sieve.point_mem _)
    (Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr (unit_at_root hp t))
      (Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr t).trans
        (Nat.modEq_zero_iff_dvd.mpr z).symm)))
end Explicit.Geometry.Placement
