import Explicit.CellSum
namespace Explicit.Products
open Real Finset
noncomputable section
variable {n p N d : ℕ}

theorem factor_remove (s : Squarefree n) (i : p ∈ n.primeFactors) :
    Squarefree (n/p) ∧ p ∉ (n/p).primeFactors ∧
    n.primeFactors = insert p (n/p).primeFactors := by
  obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp i
  have e := Nat.mul_div_cancel' b
  have k := mul_ne_zero_iff.mp (e.symm ▸ c : p*(n/p) ≠ 0)
  refine ⟨s.squarefree_of_dvd (Nat.div_dvd_of_dvd b),?_,?_⟩
  · intro t
    exact Nat.squarefree_iff_prime_squarefree.mp s p a
      ((mul_dvd_mul_left p (Nat.dvd_of_mem_primeFactors t)).trans (dvd_of_eq e))
  · exact (congrArg Nat.primeFactors e.symm).trans (by
      rw [Nat.primeFactors_mul k.1 k.2,a.primeFactors,singleton_union])

theorem layer_count (N d : ℕ) (s : Squarefree n)
    (h : ∀ q ∈ n.primeFactors, accepts (full.window N) q) :
    coeff (layers N d) n = if n.primeFactors.card = d then (d.factorial:ℝ) else 0 := by
  classical
  induction d generalizing n with
  | zero =>
    have e : n.primeFactors.card = 0 ↔ n = 1 := by
      constructor
      · intro j
        have b := Nat.prod_primeFactors_of_squarefree s
        rw [card_eq_zero.mp j,prod_empty] at b
        exact b.symm
      · rintro rfl; simp
    simp [layers,coeff,ArithmeticFunction.one_apply,e]
  | succ d ih =>
    rw [layers,List.replicate_succ,coeff_cons,filter_eq_self.mpr h]
    have z (q : ℕ) (i : q ∈ n.primeFactors) :
        coeff (layers N d) (n/q) = if n.primeFactors.card = d+1 then (d.factorial:ℝ) else 0 := by
      obtain ⟨t,u,v⟩ := factor_remove s i
      rw [ih t (fun r j => h r (v.symm ▸ mem_insert_of_mem j)),v,card_insert_of_notMem u]
      simp
    change (∑ q ∈ n.primeFactors, coeff (layers N d) (n/q)) = _
    rw [sum_congr rfl z,sum_const,nsmul_eq_mul]
    split <;> simp_all only [Nat.factorial_succ,Nat.cast_mul,mul_zero]
end
end Explicit.Products
