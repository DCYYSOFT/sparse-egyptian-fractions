import Explicit.CRT
namespace Explicit.Geometry.Placement
open Finset
variable {k K : ℕ} (S : Placement k K)

structure Avoids (H : ℕ) : Prop where
  small : ∀ p : ℕ, p.Prime → p ≤ H → ∀ a, Nat.factorial 12 * p ∣ S.v a - residue a.1
  nonzero : ∀ p : ℕ, p.Prime → H < p → ∀ a b, a ≠ b →
    S.v a ≡ S.v b [MOD p] → ¬ p ∣ S.v a
  unique : ∀ p : ℕ, p.Prime → H < p → ∀ a b c d, a ≠ b → c ≠ d →
    S.v a ≡ S.v b [MOD p] → S.v c ≡ S.v d [MOD p] →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem large_only {H : ℕ} (h : S.Avoids H) (e : Edge k)
    {p : ℕ} (hp : p.Prime) (m : p ∣ S.D e) : H < p := by
  by_contra! t
  have a := Nat.dvd_factorial (diff_facts e).1 (diff_facts e).2.1
  have f (x : Label k) : diff e*p ∣ S.v x - residue x.1 :=
    (Nat.mul_dvd_mul_right a p).trans (h.small p hp t x)
  have q : diff e*p ∣ diff e * (S.D e+1) := by
    rw [mul_add,mul_one,S.split_diff]
    have u : residue (left e).1 < residue (right e).1 :=
      (edge_facts _ _ e.property.1 e.property.2).2.2.1
    have v := S.descending e
    rw [show S.v (left e) - S.v (right e) + diff e =
        (S.v (left e) - residue (left e).1) - (S.v (right e) - residue (right e).1) by
          unfold diff; have := S.lower (right e); omega]
    exact Nat.dvd_sub (f _) (f _)
  have g := Nat.dvd_of_mul_dvd_mul_left (diff_facts e).1 q
  exact hp.not_dvd_one ((Nat.dvd_add_right m).mp g)

theorem ends_ne (e : Edge k) : left e ≠ right e := by
  intro r
  have a := order_edge e
  rw [r] at a
  exact lt_irrefl _ a

theorem edge_unit {H : ℕ} (h : S.Avoids H) (e : Edge k) :
    (S.v (left e)).Coprime (S.D e) := by
  apply Nat.coprime_of_dvd
  intro p hp a m
  exact h.nonzero p hp (S.large_only h e hp m) _ _ (ends_ne e)
    ((S.same_residue e).of_dvd m) a

theorem edge_coprime {H : ℕ} (h : S.Avoids H) (e f : Edge k) (ne : e ≠ f) :
    (S.D e).Coprime (S.D f) := by
  apply Nat.coprime_of_dvd
  intro p hp a m
  rcases h.unique p hp (S.large_only h e hp a) _ _ _ _ (ends_ne e) (ends_ne f)
    ((S.same_residue e).of_dvd a) ((S.same_residue f).of_dvd m) with ⟨u,v⟩|⟨u,v⟩
  · exact ne (Subtype.ext (Prod.ext u v))
  have t := order_edge e
  rw [u,v] at t
  exact t.not_ge (order_edge f).le
end Explicit.Geometry.Placement
