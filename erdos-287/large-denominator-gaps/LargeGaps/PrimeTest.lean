import LargeGaps.TestSquare
import LargeGaps.PrimeMain
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ)

def remain (i : Fin h) : Fin (h-1) ↪ Fin h :=
  ⟨fun j => single i (.inl j),fun _ _ e => Sum.inl.inj ((single i).injective e)⟩

theorem excluded (i : Fin h) (j : Fin (h-1)) : i ≠ remain i j := by
  intro he
  have eq := (single i).injective ((single_eq i).trans he)
  cases eq

def logPrime (x : ℕ) := if x.Prime then Real.log x else 0

theorem prime_test (i : Fin h) (N : ℕ) :
    D.primeLog i N = (L.restrictTo (remain i)).testSquare D.w D.c a b (D.part 1) N
      (fun n => logPrime (L.eval n i)) := by
  rw [primeLog,sum_filter,testSquare]
  apply sum_congr rfl
  intro n _
  rw [logPrime]
  split
  · rfl
  · rw [mul_zero]

def residueTheta (L : Lines (Fin h)) (i : Fin h) (a b : ℝ) (N q x : ℕ) :=
  ∑ n ∈ window a b N with n ≡ x [MOD q], logPrime (L.eval n i)

def controls (i : Fin h) (N : ℕ) (E : ℕ → ℝ) :=
  ∀ q : ℕ, 0 < q → (modulus D.w).Coprime q → ∀ x,
    (L.eval x i).Coprime (modulus D.w*q) →
    |residueTheta L i a b N (modulus D.w*q) x -
      (b-a)*N/(modulus D.w).totient * (q.totient:ℝ)⁻¹| ≤ E q

theorem test_control (i : Fin h) {N : ℕ} {E : ℕ → ℝ} (he : D.controls i N E)
    {S : Finset (Above D.w)} (f : S → Pick (Fin (h-1))) :
    |(∑ n ∈ (L.restrictTo (remain i)).eventSet f D.c a b N, logPrime (L.eval n i)) -
        (b-a)*N/(modulus D.w).totient * (denom true (jointMod (underlying S) f):ℝ)⁻¹| ≤
      E (jointMod (underlying S) f) := by
  obtain ⟨x,hx,t⟩ := D.screen.omitted_class (remain i) f i (excluded i)
  have e : (L.restrictTo (remain i)).eventSet f D.c a b N =
      (window a b N).filter (fun n => n ≡ x [MOD modulus D.w * jointMod (underlying S) f]) := by
    ext n
    simp only [eventSet,sample,mem_filter,and_assoc,t]
  rw [e]
  exact he _ (joint_pos (underlying_prime S) f) (joint_coprime S f) x hx
end
end LargeGaps.Design
