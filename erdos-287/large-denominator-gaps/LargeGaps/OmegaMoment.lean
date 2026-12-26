import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
namespace LargeGaps
open Finset

theorem omega_step {n : ℕ} (hn : 0 < n) {J : ℝ} (hj : 0 ≤ J) :
    (J+1)^n.primeFactors.card ≤ ∑ d ∈ n.divisors, J^d.primeFactors.card := by
  let v (t : Finset ℕ) := ∏ p ∈ t, p
  have inv (t) (ht : t ∈ n.primeFactors.powerset) : (v t).primeFactors = t :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  have eq := prod_add_one (f := fun _ => J) n.primeFactors
  simp only [prod_const] at eq
  rw [eq]
  apply sum_le_sum_of_injOn v
  · intro s hs t ht e
    exact (inv s hs).symm.trans ((congrArg Nat.primeFactors e).trans (inv t ht))
  · intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ id (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd n),hn.ne'⟩
  · intro t ht
    rw [inv t ht]
  · intros; positivity

theorem harmonic_convolution (N : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, f d) / n) ≤
    (∑ d ∈ Icc 1 N, f d / d) * ∑ m ∈ Icc 1 N, (1:ℝ)/m := by
  let T := (Icc 1 N).sigma (fun n => n.divisors)
  let v (z : Σ _ : ℕ, ℕ) := (z.2,z.1/z.2)
  have spec (z) (hz : z ∈ T) : (v z).1*(v z).2 = z.1 ∧ v z ∈ Icc 1 N ×ˢ Icc 1 N := by
    obtain ⟨h1,h2⟩ := mem_sigma.mp hz
    obtain ⟨a,b⟩ := mem_Icc.mp h1
    have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h2)
    have p := Nat.pos_of_mem_divisors h2
    have q : 0 < z.1/z.2 := Nat.div_pos (Nat.le_of_dvd a (Nat.dvd_of_mem_divisors h2)) p
    refine ⟨e,mem_product.mpr ⟨mem_Icc.mpr ⟨p,?_⟩,mem_Icc.mpr ⟨q,?_⟩⟩⟩
    · exact (Nat.le_of_dvd a (Nat.dvd_of_mem_divisors h2)).trans b
    · exact (Nat.div_le_self _ _).trans b
  simp_rw [sum_div]
  rw [sum_sigma' (σ := fun _ => ℕ) (Icc 1 N) (fun n => n.divisors) (fun n d => f d / n),
    sum_mul_sum,← sum_product']
  apply sum_le_sum_of_injOn v
  · intro z hz y hy eq
    have a := (spec z hz).1
    rw [eq, (spec y hy).1] at a
    have b := congrArg Prod.fst eq
    exact Sigma.ext a.symm (heq_of_eq b)
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (spec z hz).2
  · intro z hz
    change f z.2 / (z.1:ℝ) ≤ f z.2 / (z.2:ℝ) * (1 / ((v z).2:ℝ))
    have e : (z.2:ℝ) * ((v z).2:ℝ) = z.1 := by exact_mod_cast (spec z hz).1
    rw [div_mul_div_comm,mul_one,e]
  · intro x _ _
    exact mul_nonneg (div_nonneg (hf _) (by positivity)) (by positivity)

theorem omega_moment (N J : ℕ) :
    ∑ n ∈ Icc 1 N, ((J:ℝ)+1)^n.primeFactors.card / n ≤
      (∑ n ∈ Icc 1 N, (1:ℝ)/n)^(J+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    push_cast
    apply le_trans _ (show (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors,
        ((J:ℝ)+1)^d.primeFactors.card)/n) ≤ _ from ?_)
    · apply sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_right (omega_step (mem_Icc.mp hn).1 (by positivity)) (by positivity)
    · apply (harmonic_convolution N (fun d => ((J:ℝ)+1)^d.primeFactors.card)
        (fun _ => by positivity)).trans
      rw [pow_succ _ (J+1)]
      exact mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => by positivity)

end LargeGaps
