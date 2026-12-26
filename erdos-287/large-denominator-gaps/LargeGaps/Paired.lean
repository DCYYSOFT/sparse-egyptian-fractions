import LargeGaps.LcmWeight
import LargeGaps.ModeSum
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def paired (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R P : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (M L : Finset ℕ) (u v s t : ℕ → ℂ) :=
  ∑ a ∈ Icc 1 P, ∑ d ∈ Icc 1 P, u a * v d *
    ∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P, s x * t y *
      (if x.lcm y ∈ M then ∑ l ∈ L, mode f b N σ r R c (x.lcm y) (a.lcm d) l else 0)

theorem paired_eq (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R P : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (M L : Finset ℕ) (u v s t : ℕ → ℂ)
    (sub : M ⊆ Icc 1 (P^2)) (K : ℝ) (kp : 0 < K) :
    paired f b N σ r R P c M L u v s t =
      (K:ℂ) * lcm_modes f b N σ r R P c M L (fun m => lcm_weight P s t m/K) u v := by
  classical
  have nz : (K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr kp.ne'
  unfold paired lcm_modes
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [fold_lcm P s t (fun m => if m ∈ M then
      ∑ l ∈ L, mode f b N σ r R c m (a.lcm d) l else 0),mul_left_comm (K:ℂ)]
  congr 1
  rw [← sum_subset sub (fun m _ h => by rw [ite_eq_right h,mul_zero]),mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [ite_eq_left hm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [← mul_assoc,mul_div_cancel₀ _ nz]
end
end LargeGaps
