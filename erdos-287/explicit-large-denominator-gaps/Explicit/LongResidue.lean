import Explicit.LongPass
namespace Explicit.Design
open Geometry LargeGaps Finset
open scoped Classical
noncomputable section
variable {k H p q B n m P : ℕ} (D : Design k H p) (e : Order k H 2) (i : Fin 2)
variable (f : D.PathIndex B q)
def feasibleLong (m : ℕ) := m.Coprime q ∧ ∃ x, D.longPass e i f x ∧ m ∣ D.F x (e (.inr i))
def routesLong (P : ℕ) := (Icc 1 (P^2)).filter (D.feasibleLong e i f)
def residueLong (m : ℕ) := if h : D.feasibleLong e i f m then h.2.choose else 0

theorem residue_long (hm : m ∈ D.routesLong e i f P) :
    m.Coprime q ∧ D.longPass e i f (D.residueLong e i f m) ∧
      m ∣ D.F (D.residueLong e i f m) (e (.inr i)) := by
  have h := (mem_filter.mp hm).2
  rw [residueLong,dite_eq_left h]
  exact ⟨h.1,h.2.choose_spec⟩

theorem residue_clean (j : Fin 2) (ne : j ≠ i) (hm : m ∈ D.routesLong e i f P) :
    (D.F (D.residueLong e i f m) (e (.inr j))).Coprime
      (D.S.slope (e (.inr j))*(D.pathBase f*m)) := by
  obtain ⟨_,g,d⟩ := D.residue_long e i f hm
  have t := D.other_unit e i f g j ne
  rw [pathBase,← mul_assoc,← mul_assoc,← mul_assoc]
  exact ((D.long_unit e i f g j).mul_right (t.coprime_dvd_right g.2.2)).mul_right
    (t.coprime_dvd_right d)

theorem residue_class (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (hm : m ∈ D.routesLong e i f P) (x : ℕ) :
    (D.longPass e i f x ∧ m ∣ D.F x (e (.inr i))) ↔
      x ≡ D.residueLong e i f m [MOD D.pathBase f*m] := by
  obtain ⟨a,g,d⟩ := D.residue_long e i f hm
  have t := ((D.long_unit e i f g i).symm.coprime_dvd_right d)
  rw [mul_assoc] at t
  obtain ⟨s,b⟩ := Nat.coprime_mul_iff_left.mp t
  have c : (D.pathBase f).Coprime m := by
    rw [pathBase,← mul_assoc]
    exact b.mul_left a.symm
  rw [D.long_pass_iff e i f v u g,← Nat.modEq_and_modEq_iff_modEq_mul c]
  apply and_congr_right
  intro _
  constructor
  · intro w
    have y := (Nat.modEq_zero_iff_dvd.mpr w).trans (Nat.modEq_zero_iff_dvd.mpr d).symm
    exact Nat.ModEq.cancel_left_of_coprime s.symm (Nat.ModEq.add_right_cancel' _ y)
  · intro w
    exact Nat.modEq_zero_iff_dvd.mp (((w.mul_left (D.S.slope (e (.inr i)))).add_right
      (D.S.value D.r (e (.inr i)))).trans (Nat.modEq_zero_iff_dvd.mpr d))
end
end Explicit.Design
