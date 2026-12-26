import LargeGaps.Screen
namespace LargeGaps.Lines.Screen
open Finset
variable {ι : Type*} {L : Lines ι} {w c : ℕ} (s : L.Screen w c)
include s

theorem prime_unit (p : Above w) (i : ι) : p.val.Coprime (L.A i) :=
  p.property.1.coprime_iff_not_dvd.mpr (fun h =>
    (not_lt.mpr (Nat.le_of_dvd (L.pos i) h)) ((s.small i).trans_lt p.property.2))

theorem apart (p : Above w) (n : ℕ) (i j : ι)
    (hi : p.val ∣ L.eval n i) (hj : p.val ∣ L.eval n j) : i = j := by
  have a := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hi (L.A j))
  have b := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hj (L.A i))
  have e := b.trans a.symm
  unfold Lines.eval at e
  rw [mul_add,mul_add,mul_left_comm (L.A i) (L.A j) n] at e
  have v := Nat.ModEq.add_left_cancel' _ e
  by_contra h
  exact L.distinct i j h (v.eq_of_lt_of_lt ((s.det i j).trans_lt p.property.2)
    ((s.det j i).trans_lt p.property.2))

theorem isolated_on {n B : ℕ} (hn : n ≡ c [MOD modulus w]) (hp : 0 < n)
    (b : ∀ i, L.eval n i ≤ B) : isolated (L.eval n) (cutoff w B) := by
  refine ⟨fun i => Nat.add_pos_left (Nat.mul_pos (L.pos i) hp) _,?_,fun q => s.apart q.val n⟩
  intro i p h
  obtain ⟨pr,d,ne⟩ := Nat.mem_primeFactors.mp h
  have l : w < p := lt_of_not_ge fun e => s.safe n hn i p pr e d
  have u := (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) d).trans (b i)
  exact ⟨⟨⟨p,pr,l⟩,cutoff_covers w B _ u⟩,rfl⟩

theorem root_at (p : Above w) (i : ι) :
    ∃ x, ∀ n, p.val ∣ L.eval n i ↔ n ≡ x [MOD p.val] := by
  obtain ⟨u,h⟩ := local_root p.property.1.ne_zero (s.prime_unit p i).symm
  have d : p.val ∣ L.eval (u*L.B i) i := by
    unfold Lines.eval
    rw [show L.A i * (u * L.B i) + L.B i = (L.A i*u+1)*L.B i by ring]
    exact dvd_mul_of_dvd_left h _
  refine ⟨u*L.B i,fun n => ⟨fun hn => ?_,fun he => ?_⟩⟩
  · have eq := (Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr d).symm
    exact Nat.ModEq.cancel_left_of_coprime (s.prime_unit p i) (Nat.ModEq.add_right_cancel' _ eq)
  · exact Nat.modEq_zero_iff_dvd.mp (((he.mul_left (L.A i)).add_right (L.B i)).trans
      (Nat.modEq_zero_iff_dvd.mpr d))
end LargeGaps.Lines.Screen
