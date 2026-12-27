import Explicit.InducedCost
namespace Explicit.Products
open Real Distribution LargeGaps Finset SieveBound
open scoped Classical ComplexConjugate
noncomputable section
variable {N p q r : ℕ} {l u : ℝ}

theorem packet_sum (N p q r : ℕ) (l u : ℝ) (z : ArithmeticFunction ℝ) :
    (∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, (z n:ℂ)*packet N p r q n) =
      (∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, (z n:ℂ)) +
      ∑ x ∈ family N p, if x.q ∣ q then conj (x.val r)*probeAt ⌊l⌋₊ ⌊u⌋₊ z x else 0 := by
  simp only [packet,full,sum_insert (principal_out N p),principal_val,map_one,
    ite_eq_left (show principal.q ∣ q from one_dvd _),mul_add,mul_one,sum_add_distrib]
  congr 1
  simp only [probeAt,block,mul_sum,mul_ite,mul_zero,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun n _ => ?_
  split <;> simp [afVal,mul_left_comm]

theorem decompose (N p q r : ℕ) (l u : ℝ) (z : ArithmeticFunction ℝ) :
    ((along l u q r z:ℝ):ℂ) - ((∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, z n:ℝ):ℂ) / q.totient =
      (∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, (z n:ℂ) * defect N p r q n) +
      (∑ x ∈ family N p, if x.q ∣ q then conj (x.val r)*probeAt ⌊l⌋₊ ⌊u⌋₊ z x else 0) / q.totient := by
  simp only [defect,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,packet_sum,
    Complex.ofReal_sum,along,sum_filter]
  have e (n : ℕ) : (z n:ℂ) * (if n ≡ r [MOD q] then (1:ℂ) else 0) =
      ((if n ≡ r [MOD q] then z n else 0 : ℝ):ℂ) := by split <;> simp
  simp only [e,add_div]
  ring
end
end Explicit.Products
