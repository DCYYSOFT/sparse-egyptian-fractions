import LargeGaps.LogScale
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

def squareTuples (F : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun i => (F i).divisors.filter Squarefree)

theorem mem_squareTuples {F r : ι → ℕ} (hp : ∀ i, 0 < F i) :
    r ∈ squareTuples F ↔ ∀ i, r i ∣ F i ∧ Squarefree (r i) := by
  simp [squareTuples,Fintype.mem_piFinset,Nat.mem_divisors,(hp _).ne']

def sieveSum (F : ι → ℕ) (H : (ι → ℝ) → ℝ) (t : ℝ) :=
  ∑ r ∈ squareTuples F, realCoeff H t r

def isolated (F : ι → ℕ) (S : Finset (Above w)) :=
  (∀ i, 0 < F i) ∧
  (∀ i, ∀ p ∈ (F i).primeFactors, ∃ q : S, underlying S q = p) ∧
  (∀ q : S, ∀ i j, underlying S q ∣ F i → underlying S q ∣ F j → i = j)

def occurs (F : ι → ℕ) (p : ℕ) (j : Pick ι) :=
  ∀ i k, j = some (i,k) → p ∣ F i

def hits (F : ι → ℕ) (S : Finset (Above w)) (f : S → Pick ι) :=
  ∀ p, occurs F (underlying S p) (f p)

omit [Fintype ι] [DecidableEq ι] in
theorem used_dvd {F : ι → ℕ} {S : Finset (Above w)} {f : S → Pick ι} (h : hits F S f)
    (b : Bool) (i : ι) (q : S) (he : mark b (f q) = some i) : underlying S q ∣ F i := by
  cases e : f q with
  | none => simp [e,mark] at he
  | some j =>
    obtain ⟨i',k⟩ := j
    rw [e,mark] at he
    by_cases hk : k = (if b then 0 else 1)
    · rw [ite_eq_left hk] at he
      contradiction
    · rw [ite_eq_right hk] at he
      cases he
      exact h q _ _ e

theorem side_tuple {F : ι → ℕ} {S : Finset (Above w)} {f : S → Pick ι}
    (hp : ∀ i, 0 < F i) (h : hits F S f) (b : Bool) :
    side (underlying S) f b ∈ squareTuples F := by
  apply (mem_squareTuples hp).mpr
  intro i
  refine ⟨?_,allocated_sqfree (underlying_prime S) _ _⟩
  unfold side allocated
  apply dvd_trans _ (Nat.prod_primeFactors_dvd (F i))
  apply prod_dvd_prod_of_subset
  intro p e
  obtain ⟨q,hq,rfl⟩ := mem_image.mp e
  exact (underlying_prime S q).mem_primeFactors (used_dvd h b i q (mem_filter.mp hq).2) (hp i).ne'
end
end LargeGaps
