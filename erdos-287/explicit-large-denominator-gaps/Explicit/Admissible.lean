import Explicit.Affine
namespace Explicit.Geometry.Placement
open Finset
variable {k K H r : ℕ} (S : Placement k K)

theorem prime_injective {p A B n m : ℕ} (hp : p.Prime) (h : A.Coprime B)
    (a : p ∣ A*n+B) (b : p ∣ A*m+B) : n ≡ m [MOD p] := by
  have t : ¬p ∣ A := by
    intro u
    have v := (Nat.dvd_add_right (dvd_mul_of_dvd_left u n)).mp a
    exact hp.not_dvd_one (show p ∣ 1 from h.gcd_eq_one ▸ Nat.dvd_gcd u v)
  exact Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr t)
    (Nat.ModEq.add_right_cancel' B ((Nat.modEq_zero_iff_dvd.mpr a).trans
      (Nat.modEq_zero_iff_dvd.mpr b).symm))

theorem admissible (av : S.Avoids H) (h : S.compatible r) (hm : 26*k ≤ H)
    (p : ℕ) (hp : p.Prime) : ∃ n < p, ∀ a, ¬p ∣ S.slope a*n+S.value r a := by
  by_cases m : p ≤ H
  · have u : p.Coprime (globalProduct S.D) := Nat.coprime_prod_right_iff.mpr
      fun e _ => hp.coprime_iff_not_dvd.mpr fun v => (S.large_only av e hp v).not_ge m
    obtain ⟨t,ht⟩ := negative_inverse hp.pos u.symm
    refine ⟨t*r%p,Nat.mod_lt _ hp.pos,?_⟩
    intro a q
    have z : p ∣ globalProduct S.D * (t*r%p) + r := by
      have g := ((Nat.mod_modEq (t*r) p).mul_left (globalProduct S.D)).add_right r
      apply (g.dvd_iff dvd_rfl).mpr
      rw [← mul_assoc,← one_mul r] 
      convert dvd_mul_of_dvd_left ht r using 1
      ring
    have v : p ∣ S.v a*(globalProduct S.D * (t*r%p) + r)+1 := by
      have w := dvd_mul_of_dvd_right q (localProduct S.D a)
      rw [mul_add,← mul_assoc,mul_comm _ (S.slope a),S.slope_spec,S.value_spec h] at w
      convert w using 1
      ring
    exact unit_at_root hp v z
  · by_contra! t
    choose f hf using fun n : Fin p => t n n.isLt
    have inj : Function.Injective f := by
      intro i j e
      have a := hf i
      rw [e] at a
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt
        (prime_injective hp (S.primitive av h _) a (hf j)) i.isLt j.isLt)
    have v := Fintype.card_le_of_injective f inj
    simp only [Label,Vertex,Fintype.card_prod,Fintype.card_fin] at v
    exact m (v.trans hm)
end Explicit.Geometry.Placement
