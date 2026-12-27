import Explicit.LowTest
namespace Explicit.Products
open Finset ArithmeticFunction
noncomputable section

structure Window where
  left : ℝ
  right : ℝ

def accepts (w : Window) (n : ℕ) : Prop := n.Prime ∧ w.left < n ∧ (n:ℝ) ≤ w.right
open scoped Classical in
def single (w : Window) : ArithmeticFunction ℝ :=
  ⟨fun n => if accepts w n then 1 else 0,by simp [accepts,Nat.not_prime_zero]⟩

def coeff : List Window → ArithmeticFunction ℝ
  | [] => 1
  | w::ws => single w * coeff ws

open scoped Classical in
theorem coeff_cons (w : Window) (ws : List Window) (n : ℕ) :
    coeff (w::ws) n = ∑ p ∈ n.primeFactors with accepts w p, coeff ws (n/p) := by
  rw [coeff,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun p q => single w p * coeff ws q)]
  have e : n.primeFactors.filter (accepts w) = n.divisors.filter (accepts w) := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors,Nat.mem_divisors,accepts]
    tauto
  rw [e,sum_filter]
  exact sum_congr rfl fun p _ => by simp [single,ite_mul]

theorem coeff_nn (ws : List Window) (n : ℕ) : 0 ≤ coeff ws n := by
  classical
  induction ws generalizing n with
  | nil => simp only [coeff,ArithmeticFunction.one_apply];split <;> norm_num
  | cons w ws ih => rw [coeff_cons];exact sum_nonneg fun _ _ => ih _

theorem factor_card (ws : List Window) (n : ℕ) (h : coeff ws n ≠ 0) :
    n.primeFactors.card ≤ ws.length := by
  classical
  induction ws generalizing n with
  | nil =>
    simp [coeff,ArithmeticFunction.one_apply] at h
    subst n
    simp
  | cons w ws ih =>
    rw [coeff_cons] at h
    obtain ⟨p,t,u⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp (mem_filter.mp t).1
    have v := ih (n/p) u
    have e : n.primeFactors = {p} ∪ (n/p).primeFactors := by
      have m := Nat.mul_div_cancel' b
      have k := mul_ne_zero_iff.mp (m.symm ▸ c : p*(n/p) ≠ 0)
      exact (congrArg Nat.primeFactors m.symm).trans (by rw [Nat.primeFactors_mul k.1 k.2,a.primeFactors])
    rw [e,List.length_cons]
    exact (card_union_le _ _).trans (by rw [card_singleton];omega)

theorem coeff_bound (ws : List Window) (n : ℕ) : coeff ws n ≤ ws.length.factorial := by
  classical
  by_cases v : coeff ws n = 0
  · rw [v];positivity
  have t := factor_card ws n v
  clear v
  induction ws generalizing n with
  | nil => simp only [coeff,ArithmeticFunction.one_apply,List.length_nil,Nat.factorial_zero];split <;> norm_num
  | cons w ws ih =>
    rw [coeff_cons]
    refine (sum_le_sum (g := fun _ => (ws.length.factorial:ℝ)) ?_).trans ?_
    · intro p _
      by_cases e : coeff ws (n/p) = 0
      · rw [e];positivity
      exact ih _ (factor_card _ _ e)
    · rw [sum_const,nsmul_eq_mul,List.length_cons,Nat.factorial_succ,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans t)) (by positivity)
end
end Explicit.Products
