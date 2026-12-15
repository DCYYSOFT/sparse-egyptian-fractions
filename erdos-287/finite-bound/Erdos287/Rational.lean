import Erdos287.Finite
namespace Erdos287

/-- Usual sum of reciprocals, with both endpoint indices included. -/
def reciprocals (s : Nat → Nat) : Nat → Rat
| 0 => 1 / (s 0 : Rat)
| j+1 => reciprocals s j + 1 / (s (j+1) : Rat)

def pickedSum (S : Nat → Bool) : Nat → Rat
| 0 => 0
| n+1 => if S (n+1) then pickedSum S n + 1 / ((n+1 : Nat) : Rat) else pickedSum S n

theorem eval_frac (S : Nat → Bool) (n : Nat) :
    pickedSum S n * ((frac S n).2 : Rat) = ((frac S n).1 : Rat) := by
  induction n with
  | zero => simp [pickedSum, frac]
  | succ n ih =>
    cases hs : S (n+1)
    · simpa [pickedSum,frac,hs] using ih
    · have nz : ((n+1 : Nat) : Rat) ≠ 0 := by
        change ((n+1 : Nat) : Rat) ≠ ((0 : Nat) : Rat)
        exact fun h => Nat.succ_ne_zero n (Rat.natCast_inj.mp h)
      simp only [pickedSum,frac,hs,ite_true,Rat.natCast_mul,Rat.natCast_add]
      have hdiv : (1 : Rat) / ((n+1 : Nat) : Rat) * ((n+1 : Nat) : Rat) = 1 :=
        Rat.div_mul_cancel nz
      rw [Rat.natCast_add] at hdiv
      rw [Rat.add_mul, ← Rat.mul_assoc, ih, Rat.mul_comm ((frac S n).2 : Rat),
        ← Rat.mul_assoc ((1 : Rat) / _), hdiv, Rat.one_mul]

theorem skip (S : Nat → Bool) (a b : Nat) (hab : a ≤ b)
    (h : ∀ i, a < i → i ≤ b → S i ≠ true) : pickedSum S b = pickedSum S a := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a; rfl
  | succ n ih =>
    by_cases e : a = n+1
    · rw [e]
    · rw [pickedSum, ite_eq_right (h _ (by omega) (by omega))]
      exact ih (by omega) fun i hi hj => h i hi (by omega)

theorem seq_lt {s : Nat → Nat} {k : Nat} (inc : ∀ i, i < k → s i < s (i+1))
    (i j : Nat) (a : i < j) (b : j ≤ k) : s i < s j := by
  induction j with
  | zero => omega
  | succ n ih =>
    have hi := inc n (by omega)
    by_cases e : i = n
    · subst i; exact hi
    · have := ih (by omega) (by omega); omega

theorem read_seq {s : Nat → Nat} {k : Nat} (h0 : 2 ≤ s 0)
    (inc : ∀ i, i < k → s i < s (i+1))
    (S : Nat → Bool) (mem : ∀ i, S i = true ↔ ∃ j, j ≤ k ∧ s j = i)
    (n : Nat) (hn : n ≤ k) : pickedSum S (s n) = reciprocals s n := by
  have pos : 0 < s n := by
    by_cases e : n = 0
    · subst n; omega
    · have := seq_lt inc 0 n (by omega) hn; omega
  have pick : pickedSum S (s n) = pickedSum S (s n - 1) + 1 / (s n : Rat) := by
    have aux := pickedSum.eq_2 S (s n - 1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel pos, ite_eq_left ((mem _).mpr ⟨n,hn,rfl⟩)] at aux
    exact aux
  rw [pick]
  clear pick pos
  induction n with
  | zero =>
    have h : pickedSum S (s 0 - 1) = pickedSum S 0 := by
      apply skip _ _ _ (Nat.zero_le _)
      intro i _ hi he
      obtain ⟨j,hj,rfl⟩ := (mem i).mp he
      by_cases e : j = 0
      · subst j; omega
      · have := seq_lt inc 0 j (by omega) hj; omega
    rw [h,reciprocals,pickedSum,Rat.zero_add]
  | succ n ih =>
    have step := inc n (by omega)
    have h : pickedSum S (s (n+1) - 1) = pickedSum S (s n) := by
      apply skip _ _ _ (by omega)
      intro i lo hi he
      obtain ⟨j,hj,rfl⟩ := (mem i).mp he
      by_cases e : j = n
      · subst j; omega
      by_cases e' : j = n+1
      · subst j; omega
      by_cases l : j < n
      · have := seq_lt inc j n l (by omega); omega
      · have := seq_lt inc (n+1) j (by omega) hj; omega
    have posn : 0 < s n := by
      by_cases e : n = 0
      · subst n; omega
      · have := seq_lt inc 0 n (by omega) (by omega); omega
    have aux := pickedSum.eq_2 S (s n - 1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel posn, ite_eq_left ((mem _).mpr ⟨n,by omega,rfl⟩)] at aux
    rw [h,aux,ih (by omega),reciprocals]

theorem gap_of_unit_sum {s : Nat → Nat} {k : Nat} (hk : 1 ≤ k) (h0 : 2 ≤ s 0)
    (inc : ∀ i, i < k → s i < s (i+1)) (hu : s k ≤ 4137)
    (hsum : reciprocals s k = 1) :
    ∃ i, i < k ∧ 3 ≤ s (i+1) - s i := by
  classical
  let S := fun i => decide (∃ j, j ≤ k ∧ s j = i)
  have mem : ∀ i, S i = true ↔ ∃ j, j ≤ k ∧ s j = i := by simp [S]
  have h := eval_frac S (s k)
  rw [read_seq h0 inc S mem k (Nat.le_refl _), hsum,Rat.one_mul] at h
  exact finite_gap hk h0 inc hu S mem (Rat.natCast_inj.mp h.symm)

#print axioms gap_of_unit_sum
end Erdos287
