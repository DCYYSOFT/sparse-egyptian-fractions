import LargeGaps.Period
namespace LargeGaps
open FourierTransform
open scoped SchwartzMap

theorem rapid (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1+|x|)^k * ‖f x‖ ≤ C ∧
      (1+|x|)^k * ‖deriv f x‖ ≤ C := by
  let S := (Finset.Iic (k,1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨max 1 (2^k*S),lt_of_lt_of_le zero_lt_one (le_max_left ..),fun x => ?_⟩
  constructor
  · apply le_trans _ (le_max_right ..)
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero,
      Real.norm_eq_abs] using SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (k,1)) (k := k) le_rfl (n := 0) (Nat.zero_le _) f x
  · apply le_trans _ (le_max_right ..)
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,
      Real.norm_eq_abs] using SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (k,1)) (k := k) le_rfl (n := 1) le_rfl f x

theorem kernel_decay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, |(-2*Real.pi)*b| ≤ 1 →
      ∀ x : ℝ, DifferentiableAt ℝ (kernel f b) x ∧
      (1+|x|)^k * ‖kernel f b x‖ ≤ C ∧
      (1+|x|)^k * ‖deriv (kernel f b) x‖ ≤ C := by
  obtain ⟨C,hc,h⟩ := rapid (𝓕 f) k
  refine ⟨C+C,by positivity,fun b hb x => ?_⟩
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
    rw [← mul_assoc ((1+|x|)^k) ‖𝓕 f x‖]
    exact add_le_add v ((mul_le_mul u hb (abs_nonneg _) hc.le).trans (by simp))
end LargeGaps
