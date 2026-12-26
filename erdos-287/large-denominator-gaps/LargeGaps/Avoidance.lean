import LargeGaps.Determinants
namespace LargeGaps
open Finset

theorem avoid_primes (S : Finset ℕ) (Q h z : ℕ) (hq : 0 < Q) :
    ∃ t > z, t ≡ 1 [MOD Q^h] ∧ ∀ p ∈ S, p.Prime → ¬p ∣ Q → p ∣ t := by
  let T := S.filter (fun p => p.Prime ∧ ¬p ∣ Q)
  let P := ∏ p ∈ T, p
  have pp : 0 < P := prod_pos (fun p hp => (mem_filter.mp hp).2.1.pos)
  have cp : P.Coprime (Q^h) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨_,pr,nd⟩ := mem_filter.mp hp
    exact (pr.coprime_iff_not_dvd.mpr nd).pow_right _
  let r := Nat.chineseRemainder cp 0 1
  let y := P*Q^h*(z+1)
  have yp : P ∣ y := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have yq : Q^h ∣ y := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have yz : z+1 ≤ y := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨r.val+y,by omega,?_,?_⟩
  · simpa using r.property.2.add (Nat.modEq_zero_iff_dvd.mpr yq)
  · intro p h pr nd
    exact (dvd_prod_of_mem id (show p ∈ T from mem_filter.mpr ⟨h,pr,nd⟩)).trans
      (dvd_add (Nat.modEq_zero_iff_dvd.mp r.property.1) yp)

def NoDouble (h Q : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ i j k l : ℕ, i < j → j ≤ h → k < l → l ≤ h → i ≤ k →
    ∀ p : ℕ, p.Prime → ¬p ∣ Q → b i ≡ b j [MOD p] → b k ≡ b l [MOD p] →
      i = k ∧ j = l

theorem avoid_collisions {Q h : ℕ} {a : ℕ → ℕ} (hq : h < Q)
    (small : ∀ p : ℕ, p.Prime → p ≤ h → p ∣ Q)
    (digits : ∀ i ≤ h, Row h a 1 i ≡ Q^i [MOD Q^h]) (z : ℕ) :
    ∃ t > z, (∀ i ≤ h, Row h a t i ≡ Q^i [MOD Q^h]) ∧ NoDouble h Q (Row h a t) := by
  let I := Iic h
  let S := I.biUnion fun i => I.biUnion fun j => I.biUnion fun k =>
    I.biUnion fun l => (det a i j k l).primeFactors
  obtain ⟨t,ht,ht1,force⟩ := avoid_primes S Q h z (by omega)
  refine ⟨t,ht,fun i hi => ?_,?_⟩
  · exact (((ht1.mul_left (a i)).add_right (Offset h i))).trans (digits i hi)
  intro i j k l ij jh kl lh ik p hp nd u v
  have big : h < p := lt_of_not_ge fun e => nd (small _ hp e)
  have pt : ¬p ∣ t := by
    intro d
    have m (x : ℕ) : Row h a t x ≡ Offset h x [MOD p] := by
      simpa only [zero_add,Row] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right d (a x))).add_right (Offset h x)
    have eq := ((m i).symm.trans (u.trans (m j))).eq_of_lt_of_lt
      (by unfold Offset; omega) (by unfold Offset; omega)
    unfold Offset at eq
    omega
  have d := collision_dvd ij jh kl lh u v hp pt
  have zero : det a i j k l = 0 := by
    by_contra ne
    apply pt
    apply force p _ hp nd
    exact mem_biUnion.mpr ⟨i,mem_Iic.mpr (by omega),mem_biUnion.mpr ⟨j,mem_Iic.mpr jh,
      mem_biUnion.mpr ⟨k,mem_Iic.mpr (by omega),mem_biUnion.mpr
        ⟨l,mem_Iic.mpr lh,Nat.mem_primeFactors.mpr ⟨hp,d,ne⟩⟩⟩⟩⟩
  apply separated hq digits i j k l ij jh kl lh ik
  unfold det gap at zero
  omega
end LargeGaps
