import Explicit.Box
namespace Explicit.Sieve
open Finset
def clean (H : ℕ) (T : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 2*H < q → ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
    a ≠ b → c ≠ d → a ≡ b [MOD q] → c ≡ d [MOD q] →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def apart (p : ℕ) (T : Finset ℕ) : Prop :=
  p ≠ 1 → ∀ a ∈ T, ∀ b ∈ T, a ≡ b [MOD p] → a = b

variable {H p n q : ℕ} {T : Finset ℕ}
def free (T : Finset ℕ) (n q : ℕ) := ∀ a ∈ T, ¬n ≡ a [MOD q]

theorem old_pair (h : free T n q) {a b : ℕ} (u : a ∈ insert n T) (v : b ∈ insert n T)
    (w : a ≠ b) (t : a ≡ b [MOD q]) : a ∈ T ∧ b ∈ T := by
  rcases mem_insert.mp u with rfl|r
  · rcases mem_insert.mp v with rfl|s
    · contradiction
    · exact (h b s t).elim
  rcases mem_insert.mp v with rfl|s
  · exact (h a r t.symm).elim
  exact ⟨r,s⟩

theorem clean_step (g : clean H T) (h : ∀ i ∈ support H p T, free T n i) :
    clean H (insert n T) := by
  intro i pi m a u b v c w d z ne nf ab cd
  by_cases l : i ∈ support H p T
  · have s := old_pair (h i l) u v ne ab
    have r := old_pair (h i l) w z nf cd
    exact g i pi m a s.1 b s.2 c r.1 d r.2 ne nf ab cd
  have inj : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD i] → x = y := by
    intro x hx y hy e
    rcases lt_trichotomy x y with t|t|t
    · exact (l (support_pair m pi hy hx t e.symm)).elim
    · exact t
    · exact (l (support_pair m pi hx hy t e)).elim
  have k {x y : ℕ} (hx : x ∈ insert n T) (hy : y ∈ insert n T) (r : x ≠ y)
      (e : x ≡ y [MOD i]) : (x = n ∧ y ∈ T) ∨ (x ∈ T ∧ y = n) := by
    rcases mem_insert.mp hx with t|t <;> rcases mem_insert.mp hy with s|s
    · exact (r (t.trans s.symm)).elim
    · exact Or.inl ⟨t,s⟩
    · exact Or.inr ⟨t,s⟩
    · exact (r (inj _ t _ s e)).elim
  rcases k u v ne ab with ⟨rfl,s⟩|⟨s,rfl⟩ <;> rcases k w z nf cd with ⟨t,r⟩|⟨r,t⟩
  · subst c; exact Or.inl ⟨rfl,inj _ s _ r (ab.symm.trans cd)⟩
  · subst d; exact Or.inr ⟨rfl,inj _ s _ r (ab.symm.trans cd.symm)⟩
  · subst c; exact Or.inr ⟨inj _ s _ r (ab.trans cd),rfl⟩
  · subst d; exact Or.inl ⟨inj _ s _ r (ab.trans cd.symm),rfl⟩
end Explicit.Sieve
