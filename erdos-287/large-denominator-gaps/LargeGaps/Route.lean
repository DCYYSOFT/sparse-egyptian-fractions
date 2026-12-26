import LargeGaps.CycleMean
import LargeGaps.Slope
namespace LargeGaps
open Finset Lines
noncomputable section
variable {ι κ : Type*} {L : Lines ι} {w c : ℕ}

structure Route (L : Lines ι) (κ : Type*) (w c : ℕ) where
  sc : L.Screen w c
  e : κ ↪ ι
  i : ι
  j : ι
  ne : i ≠ j
  exi : ∀ k, i ≠ e k
  exj : ∀ k, j ≠ e k

namespace Route
variable (D : Route L κ w c) {S : Finset (Above w)}
abbrev pathMod (f : S → Pick κ) := modulus w * jointMod (underlying S) f

def pass (f : S → Pick κ) (n : ℕ) :=
  n ≡ c [MOD modulus w] ∧ hits ((L.restrictTo D.e).eval n) S f

theorem pass_iff (f : S → Pick κ) {y : ℕ} (hy : D.pass f y) (n : ℕ) :
    D.pass f n ↔ n ≡ y [MOD pathMod f] := by
  obtain ⟨x,h⟩ := (D.sc.restrictTo D.e).full_class f
  have e := (h y).mp hy
  exact (h n).trans ⟨fun a => a.trans e.symm,fun a => a.trans e⟩

theorem pass_unit (f : S → Pick κ) {n : ℕ} (hn : D.pass f n) (i : ι)
    (out : ∀ k, i ≠ D.e k) : (L.eval n i).Coprime (pathMod f) :=
  (D.sc.clean hn.1 i).mul_right (D.sc.other_unit D.e f i out hn.2)

theorem pass_both (f : S → Pick κ) {n m : ℕ} (hn : D.pass f n) (d : m ∣ L.eval n D.j) :
    (pathMod f).Coprime m ∧ (L.eval n D.i).Coprime (L.A D.i*pathMod f*m) := by
  have co : (pathMod f).Coprime m :=
    (D.pass_unit f hn D.j D.exj).symm.coprime_dvd_right d
  have a := Screen.eval_unit D.i n (D.pass_unit f hn D.i D.exi)
  refine ⟨co,a.mul_right (Nat.coprime_of_dvd ?_)⟩
  intro p hp u v
  have big : w < p := lt_of_not_ge (fun le => D.sc.safe n hn.1 D.i p hp le u)
  exact D.ne (D.sc.apart ⟨p,hp,big⟩ n D.i D.j u (v.trans d))

theorem pass_pair_iff (f : S → Pick κ) {y m : ℕ} (hy : D.pass f y)
    (d : m ∣ L.eval y D.j) (n : ℕ) :
    D.pass f n ∧ m ∣ L.eval n D.j ↔ n ≡ y [MOD pathMod f*m] := by
  have co := (D.pass_both f hy d).1
  have pc := (Screen.eval_unit (L := L) D.j y (Nat.coprime_one_right _)).symm
  rw [mul_one] at pc
  have u := (pc.coprime_dvd_right d).symm
  rw [D.pass_iff f hy,← Nat.modEq_and_modEq_iff_modEq_mul co]
  apply and_congr_right
  intro _
  constructor
  · intro e
    have h := (Nat.modEq_zero_iff_dvd.mpr e).trans (Nat.modEq_zero_iff_dvd.mpr d).symm
    exact Nat.ModEq.cancel_left_of_coprime u (Nat.ModEq.add_right_cancel' _ h)
  · intro e
    exact Nat.modEq_zero_iff_dvd.mp (((e.mul_left (L.A D.j)).add_right (L.B D.j)).trans
      (Nat.modEq_zero_iff_dvd.mpr d))
end Route
end
end LargeGaps
