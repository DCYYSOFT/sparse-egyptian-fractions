import Init
namespace Erdos287

/-- Sum over the integers 1 through n, inclusive. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f (n+1)

theorem total_mono {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) : total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih fun i hi hj => h i hi (by omega)) (h _ (by omega) (by omega))

theorem term_le_total (f : Nat → Nat) (i n : Nat) (hi : 1 ≤ i) (hn : i ≤ n) :
    f i ≤ total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : i = n+1
    · subst i; omega
    · have := ih (by omega); omega

theorem total_mod (f : Nat → Nat) (p n : Nat) :
    total f n % p = total (fun i => f i % p) n % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [Nat.add_mod, ih, ← Nat.add_mod_mod, Nat.add_mod]
    simp

def weight (S : Nat → Bool) (D i : Nat) := if S i then D / i else 0

/-- The exact cleared-denominator form. S has no selected index above M. -/
structure Candidate (S : Nat → Bool) (M : Nat) : Prop where
  start : 3 ≤ M
  last : S M = true
  stop : ∀ i, M < i → S i = false
  gap : ∀ i t, 1 ≤ i → i ≤ t → t < M → S i = true → S t = true ∨ S (t+1) = true
  unitSum : ∀ U D, M ≤ U → 0 < D → (∀ i, 1 ≤ i → i ≤ U → D % i = 0) →
    total (weight S D) U = D

def multiple (D : Nat) : Nat → Bool
  | 0 => true
  | n+1 => multiple D n && (D % (n+1) == 0)

theorem multiple_ok {D n : Nat} (h : multiple D n = true) :
    ∀ i, 1 ≤ i → i ≤ n → D % i = 0 := by
  induction n with
  | zero => intro i hi hj; omega
  | succ n ih =>
    simp only [multiple, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi hj
    by_cases e : i = n+1
    · exact e.symm ▸ h.2
    · exact ih h.1 i hi (by omega)

def blocks (U D p v : Nat) : Prop :=
  0 < D ∧ multiple D U = true ∧ D % p = 0 ∧ 0 < D / v % p ∧
    total (fun i => D / i % p) U < p

instance (U D p v : Nat) : Decidable (blocks U D p v) := by unfold blocks; infer_instance

theorem blocked {S M U D p v} (h : Candidate S M) (hu : M ≤ U)
    (hv : 1 ≤ v) (hw : v ≤ U) (b : blocks U D p v) : S v ≠ true := by
  intro he
  obtain ⟨hd, hm, hp, hvp, ht⟩ := b
  have eq := h.unitSum U D hu hd (multiple_ok hm)
  have small : total (fun i => weight S D i % p) U < p := by
    apply Nat.lt_of_le_of_lt _ ht
    apply total_mono
    intro i _ _
    cases e : S i <;> simp [weight, e]
  have z := total_mod (weight S D) p U
  rw [eq, hp, Nat.mod_eq_of_lt small] at z
  have le := term_le_total (fun i => weight S D i % p) v U hv hw
  change weight S D v % p ≤ _ at le
  have ew : weight S D v = D / v := by simp [weight, he]
  rw [ew, ← z] at le
  omega

def row (t U D p E q : Nat) : Prop :=
  blocks U D p t ∧ blocks U E q (t+1) ∧
    total (fun i => if t < i then D / i else 0) U < D

instance (t U D p E q : Nat) : Decidable (row t U D p E q) := by unfold row; infer_instance

theorem exclude {S M} (h : Candidate S M) (t U D p E q : Nat)
    (a : 1 ≤ t) (b : t < M) (c : M ≤ U) (cert : row t U D p E q) : False := by
  have l := blocked h c a (by omega : t ≤ U) cert.1
  have r := blocked h c (by omega : 1 ≤ t+1) (by omega : t+1 ≤ U) cert.2.1
  have eq := h.unitSum U D c cert.1.1 (multiple_ok cert.1.2.1)
  apply Nat.not_le_of_lt cert.2.2
  apply Nat.le_trans (Nat.le_of_eq eq.symm)
  apply total_mono
  intro i hi _
  by_cases it : t < i
  · cases e : S i <;> simp [weight, it, e]
  · have hn : S i ≠ true := fun hs => (h.gap i t hi (by omega) b hs).elim l r
    simp [weight, hn, it]
end Erdos287
