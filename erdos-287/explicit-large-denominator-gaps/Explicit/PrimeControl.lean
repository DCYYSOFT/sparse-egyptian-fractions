import Explicit.CenterBounds
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω) {k : ℕ}
theorem combine_base (U : Entry → Ω → ℝ) (n : Ω) :
    combine (lifted baseInt) U n = 0.9409*U 0 n + 0.0582*U 1 n + 0.0009*U 2 n := by
  have h (i : Entry) : lifted baseInt i * U i n =
      (if i = 0 then 0.9409*U 0 n else 0) + (if i = 1 then 0.0582*U 1 n else 0) +
        (if i = 2 then 0.0009*U 2 n else 0) := by
    have d : ∀ j : Entry, j ≠ 0 → j ≠ 1 → j ≠ 2 → baseInt j = 0 := by decide +kernel
    by_cases a : i = 0
    · subst i;norm_num [lifted,baseInt]
    by_cases b : i = 1
    · subst i;norm_num [lifted,baseInt]
    by_cases c : i = 2
    · subst i;norm_num [lifted,baseInt]
    simp [lifted,d i a b c,a,b,c]
  simp only [combine,h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

def Shape (X : Ω → ℝ) (U : Entry → Ω → ℝ) (B : ℝ) (n : Ω) :=
  (X n = 0 ∧ ∃ a b s : ℝ, 0 ≤ s ∧ U 0 n = s*a^2 ∧ U 1 n = s*a*b ∧ U 2 n = s*b^2) ∨
  (X n = 1/B ∧ ∀ i, U i n = primeValue i/B)

theorem Shape.pos {X : Ω → ℝ} {U : Entry → Ω → ℝ} {B : ℝ} {n : Ω}
    (p : 0 < B) (h : Shape X U B n) :
    0 ≤ X n ∧ X n ≤ combine (lifted baseInt) U n := by
  rw [combine_base]
  rcases h with ⟨z,a,b,s,hs,u,v,w⟩|⟨z,t⟩
  · rw [z,u,v,w]
    exact ⟨le_rfl,by linarith [mul_nonneg hs (sq_nonneg (0.97*a+0.03*b))]⟩
  · rw [z,t,t,t]
    norm_num [primeValue]
    exact ⟨by positivity,by linarith⟩

theorem prime_same {X : Ω → ℝ} {U : Entry → Ω → ℝ} {B : ℝ}
    (p : 0 < B) (h : ∀ n ∈ P.space, Shape X U B n)
    (a : |k * P.avg X - 1| ≤ 0.00000000000001) (i : Entry) :
    Same P k B X (U i) (primeValue i) 0.00000000000001 := by
  have t : P.avg (fun n => X n * U i n) = primeValue i/B * P.avg X := by
    rw [← P.scale]
    apply sum_congr rfl
    intro n m
    rcases h n m with ⟨z,_⟩|⟨_,u⟩
    · simp [z]
    · simp only [u,mul_comm (X n)]
  unfold Same
  rw [t,show k*B*(primeValue i/B*P.avg X) = primeValue i*(k*P.avg X) by field_simp]
  unfold primeValue
  split
  · simpa using a
  · norm_num
end
end Explicit
