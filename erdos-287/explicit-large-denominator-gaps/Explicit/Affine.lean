import Explicit.Avoid
namespace Explicit.Geometry.Placement
open Finset
variable {k K : ℕ} (S : Placement k K)
def outside (a : Label k) := ∏ e ∈ univ \ incident a, S.D e
def slope (a : Label k) := S.v a * S.outside a

theorem local_pos (a : Label k) : 0 < localProduct S.D a :=
  prod_pos fun e _ => S.D_pos e

theorem total_pos : 0 < globalProduct S.D := prod_pos fun e _ => S.D_pos e

theorem slope_pos (a : Label k) : 0 < S.slope a :=
  Nat.mul_pos (S.bounds a).1 (prod_pos fun e _ => S.D_pos e)

theorem slope_spec (a : Label k) :
    S.slope a * localProduct S.D a = S.v a * globalProduct S.D := by
  rw [slope,mul_assoc]
  exact congrArg _ (prod_sdiff (subset_univ (incident a)))

theorem eval {r : ℕ} (h : S.compatible r) (n : ℕ) (a : Label k) :
    S.value (globalProduct S.D*n+r) a = S.slope a * n + S.value r a := by
  apply Nat.div_eq_of_eq_mul_right (S.local_pos a)
  rw [mul_add (localProduct S.D a),S.value_spec h,← mul_assoc, mul_comm _ (S.slope a),S.slope_spec]
  ring

theorem distinct {r : ℕ} (h : S.compatible r) (a b : Label k) (ne : a ≠ b) :
    S.slope a * S.value r b ≠ S.slope b * S.value r a := by
  intro t
  have q : (S.slope a * localProduct S.D a)*(localProduct S.D b * S.value r b) =
      (S.slope b * localProduct S.D b)*(localProduct S.D a * S.value r a) := by
    linear_combination (localProduct S.D a * localProduct S.D b) * t
  rw [S.slope_spec,S.slope_spec,S.value_spec h,S.value_spec h] at q
  apply ne
  apply S.inj
  apply Nat.eq_of_mul_eq_mul_right S.total_pos
  nlinarith

theorem unit_at_root {p r v : ℕ} (hp : p.Prime) (h : p ∣ v*r+1) : ¬p ∣ r := by
  intro m
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right m v)).mp h)

theorem primitive {H r : ℕ} (av : S.Avoids H) (h : S.compatible r) (a : Label k) :
    (S.slope a).Coprime (S.value r a) := by
  apply Nat.coprime_of_dvd
  intro p hp q m
  have root : p ∣ S.v a*r+1 := by rw [← S.value_spec h a]; exact dvd_mul_of_dvd_right m _
  rcases hp.dvd_mul.mp q with g|g
  · exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left g r)).mp root)
  have no : ¬p.Coprime (S.outside a) := mt hp.coprime_iff_not_dvd.mp (not_not.mpr g)
  unfold outside at no
  rw [Nat.coprime_prod_right_iff] at no
  push Not at no
  obtain ⟨e,me,pe⟩ := no
  have de : p ∣ S.D e := by by_contra f;exact pe (hp.coprime_iff_not_dvd.mpr f)
  have ma := (mem_sdiff.mp me).2
  have b : left e ≠ a ∧ right e ≠ a := by simpa [incident] using ma
  have l := de.trans ((dvd_prod_of_mem S.D (left_mem e)).trans (h _))
  have t : S.v (left e) ≡ S.v a [MOD p] :=
    Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr (unit_at_root hp root))
      (Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr l).trans
        (Nat.modEq_zero_iff_dvd.mpr root).symm))
  rcases av.unique p hp (S.large_only av e hp de) _ _ _ _ (ends_ne e) b.1
    ((S.same_residue e).of_dvd de) t with z|z
  · exact b.2 z.2
  · exact b.1 z.1
end Explicit.Geometry.Placement
