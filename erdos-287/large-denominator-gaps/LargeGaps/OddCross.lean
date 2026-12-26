import LargeGaps.OddMass
import LargeGaps.CharMultiples
namespace LargeGaps
open Finset Filter Lines
open scoped Classical ComplexConjugate
noncomputable section

theorem straight_hits (S : Finset (Above 2)) (f : S → Pick Unit) (n : ℕ) :
    hits (straight.eval n) S f ↔ jointMod (underlying S) f ∣ n := by
  obtain ⟨x,hx⟩ := odd_screen.hits_class f
  have z : hits (straight.eval 0) S f := fun _ i _ _ => by rw [straight_eval]; exact dvd_zero _
  have e := (hx 0).mp z
  rw [hx,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun a => a.trans e.symm,fun a => a.trans e⟩

theorem odd_cross :
    ∀ᶠ N : ℕ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ Ioc N (2*N), (oddWeight N n:ℂ)*χ (n:ZMod q)‖ ≤
        (N:ℝ)^(1/2:ℝ)*(4*q) := by
  filter_upwards [odd_coeff,eventually_gt_atTop 1] with N h hn q _ χ non
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 4*q))
  let S := cutoff 2 (N^2)
  let c := fun f : S → Pick Unit => pairedCoeff soft (Real.log N)⁻¹ f
  let d := fun f : S → Pick Unit => jointMod (underlying S) f
  have e (n : ℕ) (m : n ∈ Ioc N (2*N)) :
      (oddWeight N n:ℂ)*χ (n:ZMod q) =
      ∑ f : S → Pick Unit, (c f:ℂ)*(if n ≡ 1 [MOD 2] ∧ d f ∣ n then χ (n:ZMod q) else 0) := by
    have np := lt_trans (by omega : 0 < N) (mem_Ioc.mp m).1
    rw [oddWeight,odd_screen.selected_eq np hn (by norm_num) soft_narrow,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro f _
    simp only [modulus_two,straight_hits,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,
      mul_ite,zero_mul,mul_zero,c,d,S]
  rw [sum_congr rfl e,sum_comm,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro f _
  rw [← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,← sum_filter]
  exact mul_le_mul_of_nonneg_left (char_odd_multiples non (joint_pos (underlying_prime S) f) _ _)
    (abs_nonneg _)
end
end LargeGaps
