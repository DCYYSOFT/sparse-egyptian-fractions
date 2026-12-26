import LargeGaps.Common
namespace LargeGaps
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem lcm_sum {R : Type*} [CommRing R] (P : ℕ) (u v F : ℕ → R) :
    (∑ a ∈ Icc 1 P, ∑ b ∈ Icc 1 P, u a * v b * F (a.lcm b)) =
    ∑ g ∈ Icc 1 P, ∑ t ∈ Icc 1 P, (μ t : R) *
      ∑ x ∈ Icc 1 (P/(g*t)), ∑ y ∈ Icc 1 (P/(g*t)),
        u (g*t*x) * v (g*t*y) * F (g*t^2*x*y) := by
  let U (g a b t : ℕ) := u a*v b*((μ t : R)*F (g*t^2*(a/(g*t))*(b/(g*t))))
  let H (g a b : ℕ) := ∑ t ∈ ((a/g).gcd (b/g)).divisors, U g a b t
  have start (a) (ha : a ∈ Icc 1 P) (b) (hb : b ∈ Icc 1 P) :
      u a*v b*F (a.lcm b) = ∑ g ∈ (a.gcd b).divisors, H g a b := by
    rw [← invertLcm F (mem_Icc.mp ha).1 (mem_Icc.mp hb).1]
    simp only [mul_sum,U,H]
  rw [sum_congr rfl (fun a ha => sum_congr rfl (start a ha)),common_divisors P H]
  apply sum_congr rfl
  intro g hg
  have gp : 0 < g := (mem_Icc.mp hg).1
  unfold H
  simp_rw [Nat.mul_div_cancel_left _ gp]
  rw [common_divisors (P/g) (fun t x y => U g (g*x) (g*y) t)]
  symm
  apply Eq.trans (sum_subset (show Icc 1 (P/g) ⊆ Icc 1 P from
    Icc_subset_Icc le_rfl (Nat.div_le_self P g)) ?_).symm
  · apply sum_congr rfl
    intro t ht
    have p := Nat.mul_pos gp (show 0 < t from (mem_Icc.mp ht).1)
    simp only [U,Nat.div_div_eq_div_mul,← mul_assoc g t,Nat.mul_div_cancel_left _ p,mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  · intro t ht h
    have large : P/g < t := lt_of_not_ge (fun e => h (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,e⟩))
    rw [← Nat.div_div_eq_div_mul,Nat.div_eq_of_lt large]
    simp
end LargeGaps
