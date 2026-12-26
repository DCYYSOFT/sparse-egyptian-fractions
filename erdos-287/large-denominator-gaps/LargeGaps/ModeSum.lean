import LargeGaps.ModeRegion
import LargeGaps.Reindex
namespace LargeGaps
open Finset ArithmeticFunction
open scoped SchwartzMap ArithmeticFunction.Moebius
noncomputable section

def lcm_modes (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R P : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (M L : Finset ℕ) (w u v : ℕ → ℂ) :=
  ∑ a ∈ Icc 1 P, ∑ d ∈ Icc 1 P, u a * v d *
    ∑ m ∈ M, ∑ l ∈ L, w m * mode f b N σ r R c m (a.lcm d) l

def common_modes (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R P : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (M L : Finset ℕ) (w u v : ℕ → ℂ) (g t : ℕ) :=
  modes f b N σ r R (g*t^2) c M L (Icc 1 (P/(g*t))) (Icc 1 (P/(g*t))) w
    (fun x => u (g*t*x)) (fun y => v (g*t*y))

theorem modes_bound (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R P : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (M L : Finset ℕ) (w u v : ℕ → ℂ) :
    ‖lcm_modes f b N σ r R P c M L w u v‖ ≤
    ∑ g ∈ Icc 1 P, ∑ t ∈ Icc 1 P, ‖common_modes f b N σ r R P c M L w u v g t‖ := by
  unfold lcm_modes
  rw [lcm_sum P u v (fun d => ∑ m ∈ M, ∑ l ∈ L, w m * mode f b N σ r R c m d l)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro g _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t _
  have mu : ‖(μ t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := t))
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) mu).trans
  unfold common_modes modes
  simp_rw [mul_sum]
  rw [← sum_product',← sum_product' (s := M)]
  simp_rw [← sum_product' (s := M) (t := L),← sum_product' (s := Icc 1 (P/(g*t)))]
  rw [sum_comm]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
end
end LargeGaps
