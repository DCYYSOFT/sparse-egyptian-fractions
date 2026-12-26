import LargeGaps.PartCost
namespace LargeGaps.Lines.Screen
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} {w c : ℕ} {L : Lines ι} (sc : L.Screen w c)
    {S : Finset (Above w)}

def witness (f : S → Pick ι) := (sc.full_class f).choose

theorem witness_iff (f : S → Pick ι) (n : ℕ) :
    (n ≡ c [MOD modulus w] ∧ hits (L.eval n) S f) ↔
    n ≡ sc.witness f [MOD modulus w * jointMod (underlying S) f] :=
  (sc.full_class f).choose_spec n

theorem witness_part (f : S → Pick ι) (r : ℕ) :
    sc.witness f ≡ sc.witness (onPart r f)
      [MOD modulus w * jointMod (underlying S) (onPart r f)] := by
  obtain ⟨a,b⟩ := (sc.witness_iff f _).mpr (Nat.ModEq.refl _)
  refine (sc.witness_iff _ _).mp ⟨a,?_⟩
  intro p i k e
  unfold onPart at e
  split_ifs at e
  · exact b p i k e

def residuePhase (A B : ℕ) (x : PrimitiveChar) (f : S → Pick ι) :=
  if x.q ∣ A * modulus w * jointMod (underlying S) f then
    conj (x.val (A * sc.witness f + B)) else 0

theorem phase_same (A B : ℕ) (x : PrimitiveChar) (f j : S → Pick ι)
    (e : projectPick (part_sub S x.q) j = projectPick (part_sub S x.q) f) :
    sc.residuePhase A B x j = sc.residuePhase A B x f := by
  unfold residuePhase
  have iff : x.q ∣ A * modulus w * jointMod (underlying S) j ↔
      x.q ∣ A * modulus w * jointMod (underlying S) f := by
    rw [part_dvd j,part_dvd f,part_same f j e]
  simp only [iff]
  split_ifs with d
  · have u := sc.witness_part j x.q
    rw [part_same f j e] at u
    have l := ((u.trans (sc.witness_part f x.q).symm).mul_left' A).add_right B
    have m := (part_dvd f).mp d
    rw [mul_assoc A] at m
    unfold PrimitiveChar.val
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (l.of_dvd m)]
  · rfl
end
end LargeGaps.Lines.Screen
