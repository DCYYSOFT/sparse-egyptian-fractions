import LargeGaps.TotalError
import Explicit.Oscillation
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section

def WindowBound (f : 𝓢(ℝ, ℂ)) (K : ℝ) : Prop :=
  0 < K ∧ ∀ k : ℕ, k ≤ 12 → ∀ x : ℝ, (1+|x|)^k * ‖(𝓕 f : 𝓢(ℝ, ℂ)) x‖ ≤ K ∧
    (1+|x|)^k * ‖deriv (𝓕 f : 𝓢(ℝ, ℂ)) x‖ ≤ K
theorem kernel_decay (f : 𝓢(ℝ, ℂ)) (k : ℕ) (hk : k ≤ 12) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = K+K ∧ 0 < C ∧ ∀ b : ℝ, |(-2*Real.pi)*b| ≤ 1 →
      ∀ x : ℝ, DifferentiableAt ℝ (kernel f b) x ∧
      (1+|x|)^k * ‖kernel f b x‖ ≤ C ∧
      (1+|x|)^k * ‖deriv (kernel f b) x‖ ≤ C := by
  obtain ⟨hc,u⟩ := w
  have h := u k hk
  refine ⟨K+K,rfl,by positivity,fun b hb x => ?_⟩
  let a : ℝ := (-2*Real.pi)*b
  let e (t : ℝ) := Complex.exp ((a:ℂ)*t*Complex.I)
  have unit : ‖e x‖ = 1 := by
    unfold e
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have de : HasDerivAt e (e x * ((a:ℂ)*Complex.I)) x := by
    simpa only [Complex.ofReal_one,mul_one] using
      (((hasDerivAt_id' x).ofReal_comp.const_mul (a:ℂ)).mul_const Complex.I).cexp
  have eq : kernel f b = fun t => 𝓕 f t * e t := by
    funext t
    unfold kernel e a
    push_cast
    congr 2
    ring
  rw [eq]
  have d := ((𝓕 f).differentiable x).hasDerivAt.fun_mul de
  obtain ⟨u,v⟩ := h x
  refine ⟨d.differentiableAt,?_,?_⟩
  · rw [norm_mul,unit,mul_one]
    linarith
  · rw [d.deriv]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    simp only [norm_mul,unit,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      one_mul,mul_one,mul_add]
    rw [← mul_assoc ((1+|x|)^k) ‖(𝓕 f : 𝓢(ℝ, ℂ)) x‖]
    exact add_le_add v ((mul_le_mul u hb (abs_nonneg _) hc.le).trans (by simp))
end
end LargeGaps.Effective
