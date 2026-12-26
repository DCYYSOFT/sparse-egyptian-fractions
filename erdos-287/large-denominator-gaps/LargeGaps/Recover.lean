import LargeGaps.SquareTuples
namespace LargeGaps
open Finset
variable {ι : Type*} {w : ℕ}

theorem mark_unique (x y : Pick ι) (h : ∀ b, mark b x = mark b y) : x = y := by
  have a := h false
  have b := h true
  rcases x with _|⟨i,j⟩ <;> rcases y with _|⟨l,k⟩
  · rfl
  · fin_cases k <;> simp [mark] at a b
  · fin_cases j <;> simp [mark] at a b
  · fin_cases j <;> fin_cases k <;> simp [mark] at a b ⊢ <;> assumption

theorem side_inj [DecidableEq ι] (S : Finset (Above w)) :
    Function.Injective (fun f : S → Pick ι =>
      (side (underlying S) f false,side (underlying S) f true)) := by
  intro f g h
  funext p
  apply mark_unique
  intro b
  have eq : side (underlying S) f b = side (underlying S) g b := by
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  exact congrFun (allocation_unique (underlying_prime S) (underlying_inj S) eq) p

theorem recover_prime {F r s : ι → ℕ} (p : ℕ)
    (unique : ∀ i j, p ∣ F i → p ∣ F j → i = j)
    (hr : ∀ i, r i ∣ F i) (hs : ∀ i, s i ∣ F i) :
    ∃ x : Pick ι, occurs F p x ∧
      (∀ i, mark false x = some i ↔ p ∣ r i) ∧
      (∀ i, mark true x = some i ↔ p ∣ s i) := by
  classical
  by_cases u : ∃ i, p ∣ r i
  · obtain ⟨i,h⟩ := u
    have f := h.trans (hr i)
    have a (j : ι) : i = j ↔ p ∣ r j :=
      ⟨fun e => e ▸ h,fun d => unique i j f (d.trans (hr j))⟩
    by_cases v : ∃ j, p ∣ s j
    · obtain ⟨j,k⟩ := v
      have e := unique i j f (k.trans (hs j))
      subst j
      have b (j : ι) : i = j ↔ p ∣ s j :=
        ⟨fun e => e ▸ k,fun d => unique i j f (d.trans (hs j))⟩
      refine ⟨some (i,2),?_,?_,?_⟩
      · intro j l he; cases he; exact f
      · simpa [mark] using a
      · simpa [mark] using b
    · push Not at v
      refine ⟨some (i,0),?_,?_,?_⟩
      · intro j l he; cases he; exact f
      · simpa [mark] using a
      · simp [mark,v]
  · push Not at u
    by_cases v : ∃ i, p ∣ s i
    · obtain ⟨i,h⟩ := v
      have f := h.trans (hs i)
      have b (j : ι) : i = j ↔ p ∣ s j :=
        ⟨fun e => e ▸ h,fun d => unique i j f (d.trans (hs j))⟩
      refine ⟨some (i,1),?_,?_,?_⟩
      · intro j l he; cases he; exact f
      · simp [mark,u]
      · simpa [mark] using b
    · push Not at v
      exact ⟨none,by simp [occurs],by simp [mark,u],by simp [mark,v]⟩
end LargeGaps
