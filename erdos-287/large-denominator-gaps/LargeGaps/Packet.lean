import LargeGaps.Allocation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
namespace LargeGaps
open Finset ArithmeticFunction
noncomputable section
variable {ι α : Type*} [Fintype α] [DecidableEq ι]

def packet (r : ℕ) (t : ℝ) (x : ℂ) :=
  (moebius r:ℂ) * Complex.exp (-(t:ℂ)*x*(Real.log r:ℂ))

theorem packet_pool (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (t : ℝ) (x : ℂ) :
    packet (∏ p ∈ P, p) t x = ∏ p ∈ P, -pWave p x t := by
  have hf := Nat.primeFactors_prod hp
  have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
  rw [hf] at hs
  have hn : 0 < ∏ p ∈ P, p := prod_pos fun p h => (hp p h).pos
  unfold packet
  rw [moebius_apply_of_squarefree hs,← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne').mpr hs,
    cardDistinctFactors_eq_card_primeFactors,hf,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero),
    Complex.ofReal_sum,mul_sum,Complex.exp_sum,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro p h
  rw [neg_one_mul,pWave,Complex.cpow_def_of_ne_zero (by exact_mod_cast (hp p h).ne_zero),
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast,mul_comm]

theorem packet_product [Fintype ι] {v : α → ℕ} (hp : ∀ p, (v p).Prime)
    (hv : Function.Injective v) (a : α → Option ι) (x : ι → ℂ) (t : ℝ) :
    ∏ p, wavePiece (v p) t x (a p) = ∏ i, packet (allocated v a i) t (x i) := by
  have h (i : ι) : packet (allocated v a i) t (x i) =
      ∏ p, if a p = some i then -pWave (v p) (x i) t else 1 := by
    rw [allocated,packet_pool _ (pool_prime hp a i),pool,prod_image hv.injOn,prod_filter]
  simp_rw [h]
  rw [prod_comm]
  apply prod_congr rfl
  intro p _
  cases a p with
  | none => simp [wavePiece]
  | some i => simp [wavePiece]
end
end LargeGaps
