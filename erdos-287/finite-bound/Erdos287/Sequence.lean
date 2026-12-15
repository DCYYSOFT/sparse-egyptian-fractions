import Erdos287.Basic

namespace Erdos287

/-- Numerator and denominator for the first n selected unit fractions.
No division, rounding, reduction or floating point arithmetic is involved. -/
def frac (S : Nat → Bool) : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 =>
    let (a,b) := frac S n
    if S (n+1) then (a*(n+1)+b, b*(n+1)) else (a,b)

theorem clear {D n : Nat} (S : Nat → Bool)
    (hd : ∀ i, 1 ≤ i → i ≤ n → D % i = 0) :
    (frac S n).1 * D = total (weight S D) n * (frac S n).2 := by
  induction n with
  | zero => simp [frac, total]
  | succ n ih =>
    have h := ih fun i hi hj => hd i hi (by omega)
    have e : D / (n+1) * (n+1) = D :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hd _ (by omega) (by omega)))
    cases hs : S (n+1)
    · simpa [frac, hs, total, weight] using h
    · simp only [frac, hs, ite_true, total, weight, Nat.add_mul]
      congr 1
      · rw [Nat.mul_assoc, Nat.mul_comm (n+1) D, ← Nat.mul_assoc, h, Nat.mul_assoc]
      · rw [Nat.mul_comm (frac S n).2 (n+1), ← Nat.mul_assoc, e, Nat.mul_comm]

theorem frac_pos (S : Nat → Bool) (n : Nat) : 0 < (frac S n).2 := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    cases hs : S (n+1) <;> simp [frac, hs, ih]

theorem extend {S : Nat → Bool} {M : Nat} (hs : ∀ i, M < i → S i = false)
    (U : Nat) (hu : M ≤ U) : frac S U = frac S M := by
  induction U with
  | zero => have : M = 0 := by omega
            subst M; rfl
  | succ n ih =>
    by_cases he : M = n+1
    · rw [he]
    · simpa [frac, hs (n+1) (by omega)] using ih (by omega)

theorem exact_sum {S : Nat → Bool} {M : Nat} (hs : ∀ i, M < i → S i = false)
    (he : (frac S M).1 = (frac S M).2) (U D : Nat) (hu : M ≤ U)
    (hd : ∀ i, 1 ≤ i → i ≤ U → D % i = 0) : total (weight S D) U = D := by
  have h := clear S hd
  rw [extend hs U hu, he, Nat.mul_comm (frac S M).2 D] at h
  exact Nat.mul_right_cancel (frac_pos S M) h.symm

/-- A sequence indexed from zero to k, with k the last index. -/
structure Chain (s : Nat → Nat) (k : Nat) : Prop where
  two : 1 ≤ k
  first : 2 ≤ s 0
  inc : ∀ i, i < k → s i < s (i+1)
  short : ∀ i, i < k → s (i+1) ≤ s i + 2

theorem Chain.segment {s k} (h : Chain s k) (a m : Nat) (hm : a+m ≤ k) :
    s a + m ≤ s (a+m) ∧ s (a+m) ≤ s a + 2*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ih (by omega)
    have := h.inc (a+m) (by omega)
    have := h.short (a+m) (by omega)
    simp only [← Nat.add_assoc]
    omega

theorem Chain.cover {s k} (h : Chain s k) (t : Nat) (ht : t < s k)
    (j : Nat) (hj : j ≤ k) (hl : s j ≤ t) :
    ∃ i, i ≤ k ∧ (s i = t ∨ s i = t+1) := by
  suffices ∀ n, j ≤ n → n ≤ k → t < s n → ∃ i, i ≤ k ∧ (s i = t ∨ s i = t+1) from
    this k hj (Nat.le_refl _) ht
  intro n
  induction n with
  | zero =>
    intro a b c
    have : j = 0 := by omega
    subst j; omega
  | succ n ih =>
    intro a b c
    have l : j ≤ n := by
      by_cases e : j = n+1
      · subst j; omega
      · omega
    by_cases e : t < s n
    · exact ih l (by omega) e
    · have := h.short n (by omega)
      by_cases f : s n = t
      · exact ⟨n, by omega, Or.inl f⟩
      · exact ⟨n+1,b,Or.inr (by omega)⟩

theorem Chain.candidate {s k} (h : Chain s k) (S : Nat → Bool)
    (mem : ∀ i, S i = true ↔ ∃ j, j ≤ k ∧ s j = i)
    (eq : (frac S (s k)).1 = (frac S (s k)).2) : Candidate S (s k) := by
  have stop : ∀ i, s k < i → S i = false := by
    intro i hi
    cases e : S i with
    | false => rfl
    | true =>
      obtain ⟨j,hj,rfl⟩ := (mem i).mp e
      have l := (h.segment j (k-j) (by omega)).1
      rw [Nat.add_sub_of_le hj] at l
      omega
  refine ⟨?_, (mem _).mpr ⟨k,Nat.le_refl _,rfl⟩, stop, ?_, ?_⟩
  · have l := (h.segment 0 k (by omega)).1
    rw [Nat.zero_add] at l
    have := h.first
    have := h.two
    omega
  · intro i t _ hit ht he
    obtain ⟨j,hj,rfl⟩ := (mem i).mp he
    obtain ⟨w,hw,hw'⟩ := h.cover t ht j hj hit
    exact hw'.elim (fun e => Or.inl ((mem _).mpr ⟨w,hw,e⟩))
      (fun e => Or.inr ((mem _).mpr ⟨w,hw,e⟩))
  · exact fun U D hu _ hd => exact_sum stop eq U D hu hd
end Erdos287
