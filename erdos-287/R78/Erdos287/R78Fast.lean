import Erdos287.R77Batch

namespace Erdos287.R78
open Erdos287.R9 Erdos287.R77

/-- Factor the two Lucas exponents through the common power q^(r-1).
    The two integer equalities are checked in every row. -/
def quick (r : Row) : Bool :=
  let p := threshold r + 1
  let n := r.1^(r.2-1)
  let z := Nat.powMod (p-4) n p
  (p-1)/2 == n*r.1 && (p-1)/r.1 == n*2 && p%2 == 1 &&
  Nat.powMod z r.1 p == p-1 && Nat.powMod z 2 p != 1 &&
  2*r.1^r.2 == p-1

theorem pow_split (a n k p : ℕ) :
    Nat.powMod a (n*k) p = Nat.powMod (Nat.powMod a n p) k p := by
  simp only [Nat.powMod_def, Nat.pow_mul]
  exact Nat.pow_mod (a^n) k p

theorem quick_correct (r : Row) (h : quick r) : topCheck r := by
  simp only [quick, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,hodd⟩,hpow⟩,hne⟩,hprod⟩ := h
  simp only [topCheck, checkLucas, Bool.and_eq_true, List.all_cons, List.all_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨⟨⟨hodd, ?_⟩, ⟨Or.inl trivial,Or.inr ?_,trivial⟩⟩,hprod⟩
  · rw [h1, pow_split]
    exact hpow
  · rw [h2, pow_split]
    exact hne

theorem fast_block (rs : List Row) (n k : ℕ) (cs : List Cert)
    (tail : Certified (rs.drop (n+k)))
    (bases : checkBases ((rs.drop n).take k) cs)
    (tops : ((rs.drop n).take k).all quick) : Certified (rs.drop n) :=
  add_block rs n k cs tail bases (List.all_eq_true.mpr fun r hr =>
    quick_correct r (List.all_eq_true.mp tops r hr))

#print axioms quick_correct
end Erdos287.R78
