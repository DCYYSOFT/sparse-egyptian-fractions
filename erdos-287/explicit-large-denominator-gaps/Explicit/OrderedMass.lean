import Explicit.CompositionLimit
namespace Explicit.Lattice
open Real Finset Products
noncomputable section

def ordered : (d r : ℕ) → ((Fin d → ℕ) → ℝ) → ℝ
  | 0,r,f => if r = 0 then f Fin.elim0 else 0
  | d+1,r,f => ∑ i ∈ Ioc 0 r, ordered d (r-i) (fun y => f (Fin.cons i y)) / i

theorem ordered_sum {α : Type*} (S : Finset α) (d r : ℕ) (f : α → (Fin d → ℕ) → ℝ) :
    ordered d r (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, ordered d r (f i) := by
  induction d generalizing r with
  | zero => by_cases p : r = 0 <;> simp [ordered,p]
  | succ d ih =>
    simp only [ordered]
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_div]
    exact congrArg (fun z : ℝ => z/i) (ih (r-i) (fun k y => f k (Fin.cons i y)))

theorem ordered_mul (d r : ℕ) (c : ℝ) (f : (Fin d → ℕ) → ℝ) :
    ordered d r (fun x => c*f x) = c*ordered d r f := by
  induction d generalizing r with
  | zero => by_cases p : r = 0 <;> simp [ordered,p]
  | succ d ih =>
    rw [ordered,ordered,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_div_assoc,ih (r-i) (fun y => f (Fin.cons i y))]

theorem ordered_congr (d r : ℕ) (f g : (Fin d → ℕ) → ℝ)
    (h : ∀ x, (∀ i, 0 < x i) → (∑ i, x i) = r → f x = g x) :
    ordered d r f = ordered d r g := by
  induction d generalizing r with
  | zero =>
    rw [ordered,ordered]
    split
    · exact h _ (fun i => Fin.elim0 i) (by simp_all)
    · rfl
  | succ d ih =>
    rw [ordered,ordered]
    refine sum_congr rfl fun i t => congrArg (fun z : ℝ => z/i) (ih _ _ _ ?_)
    intro y p e
    apply h
    · intro k
      cases k using Fin.cases with
      | zero => exact (mem_Ioc.mp t).1
      | succ k => simpa using p k
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,e]
      exact Nat.add_sub_of_le (mem_Ioc.mp t).2
end
end Explicit.Lattice
