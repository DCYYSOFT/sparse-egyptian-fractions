import Init

namespace Erdos287.R9

/-- Multiply each selected reciprocal among 1,...,5 by their common
denominator 60. The selected numbers are distinct. -/
def scaledFive (a b c d e : Bool) : Nat :=
  (if a then 60 else 0) + (if b then 30 else 0) + (if c then 20 else 0) +
  (if d then 15 else 0) + (if e then 12 else 0)

def fiveClear (q : Nat) : Prop :=
  ∀ a b c d e : Bool, 0 < scaledFive a b c d e → ¬ q ∣ scaledFive a b c d e

instance (q : Nat) : Decidable (fiveClear q) := by
  unfold fiveClear
  infer_instance

theorem five_clear {q : Nat} (hq : 137 < q ∨ q = 53 ∨ q = 131) : fiveClear q := by
  rcases hq with h | rfl | rfl
  · intro a b c d e hpos hdiv
    have le := Nat.le_of_dvd hpos hdiv
    have bound : ∀ a b c d e : Bool, scaledFive a b c d e ≤ 137 := by decide +kernel
    have := bound a b c d e
    omega
  · decide +kernel
  · decide +kernel

theorem two_clear {p : Nat} (hp : 3 < p) (a b : Bool) :
    let n := (if a then 2 else 0) + (if b then 1 else 0)
    0 < n → ¬ p ∣ n := by
  intro n hn hd
  have h := Nat.le_of_dvd hn hd
  dsimp [n] at h hn
  cases a <;> cases b <;> simp_all <;> omega

#print axioms five_clear
#print axioms two_clear
end Erdos287.R9
