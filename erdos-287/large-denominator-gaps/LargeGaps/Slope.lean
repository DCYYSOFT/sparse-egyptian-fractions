import LargeGaps.SubLines
namespace LargeGaps.Lines.Screen
open Finset
variable {ι : Type*} {w c : ℕ} {L : Lines ι} (sc : L.Screen w c)

include sc in
theorem slope_totient (i : ι) {q : ℕ} (hq : 0 < q) (co : (modulus w).Coprime q) :
    (L.A i * (modulus w*q)).totient = L.A i * ((modulus w).totient*q.totient) := by
  have p := L.pos i
  have m := modulus_pos w
  have sub : (L.A i).primeFactors ⊆ (modulus w*q).primeFactors := by
    intro d hd
    obtain ⟨pr,h,_⟩ := Nat.mem_primeFactors.mp hd
    have dl := (Nat.le_of_dvd p h).trans (sc.small i)
    have mem : (⟨d,pr⟩ : Nat.Primes) ∈ below w :=
      mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le dl))
    exact Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_left
      (dvd_prod_of_mem (fun z : Nat.Primes => z.val) mem) _,by positivity⟩
  rw [← Nat.totient_mul co]
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.totient_eq_mul_prod_factors,Nat.primeFactors_mul p.ne' (by positivity),
    union_eq_right.mpr sub,Nat.cast_mul,Nat.cast_mul (L.A i) (modulus w*q).totient,Nat.totient_eq_mul_prod_factors,mul_assoc]

theorem eval_unit (i : ι) (x : ℕ) {q : ℕ} (co : (L.eval x i).Coprime q) :
    (L.eval x i).Coprime (L.A i*q) := by
  apply Nat.Coprime.mul_right _ co
  unfold eval
  rw [Nat.coprime_comm,add_comm,mul_comm (L.A i) x,Nat.coprime_add_mul_right_right]
  exact L.primitive i
end LargeGaps.Lines.Screen
