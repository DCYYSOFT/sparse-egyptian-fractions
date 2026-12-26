import LargeGaps.SubLines
namespace LargeGaps
open Finset Lines
noncomputable section
variable {ι : Type*} {w c n N : ℕ} {L : Lines ι}
def blanket (S : Finset (Above w)) := ∏ p ∈ S, p.val

def trim (S : Finset (Above w)) (F : ι → ℕ) (i : ι) := (F i).gcd (blanket S)

theorem blanket_pos (S : Finset (Above w)) : 0 < blanket S :=
  prod_pos (fun p _ => p.property.1.pos)

theorem blanket_dvd (S : Finset (Above w)) (p : S) : underlying S p ∣ blanket S :=
  dvd_prod_of_mem (fun q : Above w => q.val) p.property

theorem trim_hits (S : Finset (Above w)) (F : ι → ℕ) (f : S → Pick ι) :
    hits (trim S F) S f ↔ hits F S f :=
  ⟨fun a p i k e => (a p i k e).trans (Nat.gcd_dvd_left _ _),
    fun a p i k e => Nat.dvd_gcd (a p i k e) (blanket_dvd S p)⟩

theorem Lines.Screen.trim_isolated (sc : L.Screen w c) (S : Finset (Above w)) (n : ℕ) :
    isolated (trim S (L.eval n)) S := by
  refine ⟨fun _ => Nat.gcd_pos_of_pos_right _ (blanket_pos S),?_,?_⟩
  · intro i p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨q,m,u⟩ := (pr.prime.dvd_finsetProd_iff _).mp (d.trans (Nat.gcd_dvd_right _ (blanket S)))
    refine ⟨⟨q,m⟩,?_⟩
    exact (not_ne_iff.mp (fun h => pr.coprime_iff_not_dvd.mp ((Nat.coprime_primes pr q.property.1).mpr h) u)).symm
  · intro p i j a b
    exact sc.apart p.val n i j (a.trans (Nat.gcd_dvd_left _ _)) (b.trans (Nat.gcd_dvd_left _ _))

theorem Lines.Screen.in_blanket (sc : L.Screen w c) (pre : n ≡ c [MOD modulus w])
    (i : ι) {d B : ℕ} (sf : Squarefree d) (dv : d ∣ L.eval n i) (small : d ≤ B) :
    d ∣ blanket (cutoff w B) := by
  let S := cutoff w B
  rw [← Nat.prod_primeFactors_of_squarefree sf]
  have z : d.primeFactors ⊆ S.image Subtype.val := by
    intro p hp
    obtain ⟨pr,h,ne⟩ := Nat.mem_primeFactors.mp hp
    have big : w < p := lt_of_not_ge (fun le => sc.safe _ pre i p pr le (h.trans dv))
    exact mem_image.mpr ⟨⟨p,pr,big⟩,cutoff_covers w B _
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h).trans small),rfl⟩
  have e := prod_dvd_prod_of_subset _ _ id z
  rw [prod_image Subtype.val_injective.injOn] at e
  exact e
end
end LargeGaps
