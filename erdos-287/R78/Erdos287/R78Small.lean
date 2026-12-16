import Erdos287.R78Fast

namespace Erdos287.R78
open Erdos287.R9 Erdos287.R77 Mathlib.Tactic.Primality

/-- For an odd common exponent, compute with base 4 first. -/
theorem flip {p n : ℕ} (hp : 4 ≤ p) (ho : n%2=1)
    (hz : 0 < powMod 4 n p) :
    Nat.powMod (p-4) n p = p - powMod 4 n p := by
  have hlt : powMod 4 n p < p := by
    rw [powMod_def]
    exact Nat.mod_lt _ (by omega)
  have eq : (((p-4)^n : ℕ) : ZMod p) = ((p - powMod 4 n p : ℕ) : ZMod p) := by
    rw [Nat.cast_pow, Nat.cast_sub hp, Nat.cast_sub hlt.le, ZMod.natCast_self,
      zero_sub, zero_sub, (Nat.odd_iff.mpr ho).neg_pow, powMod_def, ZMod.natCast_mod,
      Nat.cast_pow]
  rw [Nat.powMod_def, (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq]
  exact Nat.mod_eq_of_lt (by omega)

def small (r : Row) : Bool :=
  let p := threshold r + 1
  let n := r.1^(r.2-1)
  let x := powMod 4 n p
  let z := p - x
  decide (4 ≤ p) && n%2 == 1 && decide (0 < x) &&
  ((p-1)/2 == n*r.1 && (p-1)/r.1 == n*2 && p%2 == 1 &&
    Nat.powMod z r.1 p == p-1 && Nat.powMod z 2 p != 1 &&
    2*r.1^r.2 == p-1)

theorem small_correct (r : Row) (h : small r) : topCheck r := by
  simp only [small, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,ho⟩,hz⟩,ht⟩ := h
  apply quick_correct
  simpa only [quick, flip hp ho hz, Bool.and_eq_true, beq_iff_eq] using ht

theorem small_block (rs : List Row) (n k : ℕ) (cs : List Cert)
    (tail : Certified (rs.drop (n+k)))
    (bases : checkBases ((rs.drop n).take k) cs)
    (tops : ((rs.drop n).take k).all small) : Certified (rs.drop n) :=
  add_block rs n k cs tail bases (List.all_eq_true.mpr fun r hr =>
    small_correct r (List.all_eq_true.mp tops r hr))

#print axioms small_correct
end Erdos287.R78
