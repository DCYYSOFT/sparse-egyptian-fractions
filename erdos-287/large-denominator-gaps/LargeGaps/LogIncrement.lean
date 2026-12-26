import LargeGaps.PrimeProbe
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def probeFactor (ψ : 𝓢(ℝ,ℂ)) (N n : ℕ) := kernelAt ψ N n*(Real.log n:ℂ)

theorem increment_log {n : ℕ} (p : 0 < n) :
    (Real.log (↑(n+1:ℕ)) - Real.log n)*n ≤ 1 := by
  have np : 0 < (n:ℝ) := by positivity
  rw [← Real.log_div (by positivity) np.ne']
  apply (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by positivity)) np.le).trans
  rw [sub_mul,div_mul_cancel₀ _ np.ne',one_mul]
  simp

theorem probe_factor_bound (ψ : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N X : ℕ, 0 < X →
      ‖probeFactor ψ N X‖ ≤ C*logSize X ∧
      ∀ n ∈ Ico 1 X, ‖probeFactor ψ N (n+1)-probeFactor ψ N n‖*n ≤ C*logSize X := by
  obtain ⟨C,c,h⟩ := rapid ψ 0
  simp only [pow_zero,one_mul] at h
  refine ⟨C,c,?_⟩
  intro N X xp
  have l := Real.log_nonneg (by exact_mod_cast xp : (1:ℝ) ≤ X)
  constructor
  · rw [probeFactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
    exact mul_le_mul (h _).1 (le_add_of_nonneg_left zero_le_one) l c.le
  intro n m
  obtain ⟨p,t⟩ := mem_Ico.mp m
  have g := Real.log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ n)
  have u := Real.log_le_log (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr (Nat.le_succ n))
  have v := Real.log_le_log (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr t.le)
  let d := Real.log (↑(n+1:ℕ))-Real.log n
  have z : ‖kernelAt ψ N (n+1)-kernelAt ψ N n‖ ≤ C*d := by
    have e := Convex.norm_image_sub_le_of_norm_deriv_le (fun r _ => ψ.differentiable r)
      (fun r _ => (h r).2) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ (Real.log n-Real.log N)) (Set.mem_univ (Real.log (↑(n+1:ℕ))-Real.log N))
    rw [sub_sub_sub_cancel_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u)] at e
    exact e
  have eq : probeFactor ψ N (n+1)-probeFactor ψ N n =
      kernelAt ψ N (n+1)*d + (kernelAt ψ N (n+1)-kernelAt ψ N n)*(Real.log n:ℂ) := by
    unfold probeFactor d
    rw [Complex.ofReal_sub]
    ring
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg n)).trans
  have dp : 0 ≤ d := sub_nonneg.mpr u
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg dp,abs_of_nonneg g]
  have q := add_le_add (mul_le_mul_of_nonneg_right (h (Real.log (↑(n+1:ℕ))-Real.log N)).1 dp)
    (mul_le_mul z v g (by positivity))
  apply (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg n)).trans
  rw [logSize]
  unfold d
  convert mul_le_mul_of_nonneg_left (increment_log p) (by positivity : 0 ≤ C*(1+Real.log X)) using 1 <;>
    ring
end
end LargeGaps
