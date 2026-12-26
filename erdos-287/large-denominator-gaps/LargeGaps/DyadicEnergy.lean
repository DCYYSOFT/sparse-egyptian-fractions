import LargeGaps.PrefixEnergy
namespace LargeGaps.PrimitiveChar
open Finset Filter ArithmeticFunction
noncomputable section

theorem dyadic_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset PrimitiveChar) (R : ℕ), 0 < R → (∀ x ∈ I, x.q ≤ R) →
      ∀ k : ℕ, ∀ z : ℕ → ℂ, (∀ n ∈ Ioc 0 (2^k), ‖z n‖ ≤ vonMangoldt n) →
      energy I 0 (2^k) z ≤ C*((2:ℝ)^k)^2 + C*2^k*(R:ℝ)^18 := by
  obtain ⟨A,ap,t⟩ := mangoldt_bessel
  obtain ⟨Q,b⟩ := eventually_atTop.mp t
  let C := A + 512*((Q:ℝ)+1)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro I R rp h k
  have r : (1:ℝ) ≤ R := by exact_mod_cast rp
  have short (N : ℕ) (np : 0 < N) (le : N ≤ 2*(Q+1)*R^16)
      (z : ℕ → ℂ) (u : ∀ n ∈ Ioc 0 N, ‖z n‖ ≤ vonMangoldt n) :
      energy I 0 N z ≤ C*(N:ℝ)^2 + C*N*(R:ℝ)^18 := by
    apply (energy_trivial h np u).trans
    have l : (N:ℝ) ≤ 2*(Q+1)*(R:ℝ)^16 := by exact_mod_cast le
    have a := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 256*(R:ℝ)^2*N)
    unfold C
    apply le_add_of_nonneg_of_le (by positivity)
    nlinarith only [a,show (0:ℝ) ≤ A*N*(R:ℝ)^18 by positivity]
  induction k with
  | zero =>
    intro z u
    simpa using short (2^0) (by decide) (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) z u
  | succ k ih =>
    intro z u
    rw [pow_succ'] at u ⊢
    by_cases m : 2*2^k ≤ 2*(Q+1)*R^16
    · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ' (2:ℝ) k] using
        short _ (by positivity) m z u
    have l : Q ≤ 2^k ∧ R^16 ≤ 2^k := by
      have v : Q+1 ≤ (Q+1)*R^16 := Nat.le_mul_of_pos_right _ (by positivity)
      have w : R^16 ≤ (Q+1)*R^16 := Nat.le_mul_of_pos_left _ (by positivity)
      rw [mul_assoc] at m
      omega
    have lo := ih z (fun n e => u n (mem_Ioc.mpr ⟨(mem_Ioc.mp e).1,by have := (mem_Ioc.mp e).2; omega⟩))
    have hi : energy I (2^k) (2*2^k) z ≤ A*((2:ℝ)^k)^2 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using! b _ l.1 I R l.2 h z
        (fun n e => u n (mem_Ioc.mpr ⟨by have := (mem_Ioc.mp e).1; omega,(mem_Ioc.mp e).2⟩))
    apply (energy_split _ _ _).trans
    rw [pow_succ' (2:ℝ) k]
    have le : A ≤ C := by unfold C; linarith
    linarith only [lo,hi,mul_le_mul_of_nonneg_right le (sq_nonneg ((2:ℝ)^k))]
end
end LargeGaps.PrimitiveChar
