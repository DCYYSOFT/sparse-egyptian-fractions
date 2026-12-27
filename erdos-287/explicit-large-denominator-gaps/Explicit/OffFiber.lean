import Explicit.PrimeTransfer
namespace Explicit.Design
open Geometry Finset LargeGaps Real
noncomputable section
variable {k H p d B N : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H d)

def offCoeff (N : ℕ) (f : D.poolAt B → Pick (Fin (H-d))) :=
  Lines.pairedCoeff (D.sectionAt l e) (log N)⁻¹ f

theorem section_bound (r : Fin (H-d) → ℝ) (u : ∀ i, 0 ≤ r i) :
    |D.sectionAt l e r| ≤ 1 := by
  apply D.tail_bound
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  cases a with
  | inl i => simpa using u i
  | inr i => simp

def levels (N : ℕ) := Icc 1 ⌊(N:ℝ)^(2*delta)⌋₊
def copies (H q : ℕ) := ((H:ℝ)*3+1)^q.primeFactors.card

theorem fiber_error (h : 1 < N) (G : (D.poolAt B → Pick (Fin (H-d))) → ℝ)
    (E : ℕ → ℝ) (nn : ∀ q, 0 ≤ E q)
    (u : ∀ f, D.joint f ∈ levels N → |G f| ≤ E (D.joint f)) :
    |∑ f, D.offCoeff l e N f * G f| ≤ ∑ q ∈ levels N, copies H q * E q := by
  classical
  let J := fun f : D.poolAt B → Pick (Fin (H-d)) => D.joint f
  let X := fun f => D.offCoeff l e N f * G f
  have eq (f) : X f = ∑ q ∈ levels N, if J f = q then X f else 0 := by
    by_cases a : J f ∈ levels N
    · simp [a]
    · have z : D.offCoeff l e N f = 0 := by
        by_contra v
        exact a (paired_size (D.section_narrow l e) h f v)
      simp [X,z]
  change |∑ f, X f| ≤ _
  rw [sum_congr rfl (fun f _ => eq f),sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro q m
  rw [← sum_filter]
  have c : (((univ.filter fun f => J f = q).card):ℝ) ≤ copies H q := by
    have v := fiber_count (ι := Fin (H-d)) (D.poolAt B) q
    rw [Fintype.card_fin] at v
    unfold copies
    exact_mod_cast v.trans (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_right 3 (Nat.sub_le H d)) 1) _)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right c (nn _)))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro f t
  have a : D.joint f = q := (mem_filter.mp t).2
  have z := paired_bound (D.section_bound l e) h f
  rw [one_pow] at z
  unfold X
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) z).trans
    ((u f (a.symm ▸ m)).trans_eq (congrArg E a))
end
end Explicit.Design
