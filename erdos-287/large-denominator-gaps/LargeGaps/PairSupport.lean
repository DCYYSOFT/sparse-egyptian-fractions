import LargeGaps.FiberSize
namespace LargeGaps
open Finset ArithmeticFunction
noncomputable section
variable {ι κ : Type*} [Fintype ι] {w N : ℕ} {S : Finset (Above w)} {s : ℝ}

theorem tensor_bound (U : Finset κ) (f : κ → ι → SmoothLine)
    (h : narrow (tensorSum U f) s) :
    ∃ K : ℝ, 0 < K ∧ ∀ r, (∀ i, 0 ≤ r i) → |tensorSum U f r| ≤ K := by
  have c : Continuous (tensorSum U f) := by
    apply continuous_finsetSum
    intro a _
    apply continuous_finsetProd
    intro i _
    exact (f a i).smooth.continuous.comp (continuous_apply i)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => s)).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨max 1 K,by positivity,?_⟩
  intro r hr
  by_cases e : tensorSum U f r = 0
  · rw [e,abs_zero]; positivity
  exact (hK r ⟨hr,narrow_coord h r hr e⟩).trans (le_max_right _ _)

theorem coeff_bound {K : ℝ} {H : (ι → ℝ) → ℝ} (h : ∀ r, (∀ i, 0 ≤ r i) → |H r| ≤ K)
    (hn : 1 < N) (r : ι → ℕ) (hp : ∀ i, 0 < r i) :
    |realCoeff H (Real.log N)⁻¹ r| ≤ K := by
  have n : 1 < (N:ℝ) := by exact_mod_cast hn
  rw [realCoeff,abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_)
  · exact h _ (fun i => mul_nonneg (inv_nonneg.mpr (Real.log_pos n).le)
      (Real.log_nonneg (by exact_mod_cast hp i)))
  · rw [abs_prod]
    apply prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    exact_mod_cast (abs_moebius_le_one (n := r i))

variable [DecidableEq ι]
open Lines

theorem paired_bound {K : ℝ} {H : (ι → ℝ) → ℝ} (h : ∀ r, (∀ i, 0 ≤ r i) → |H r| ≤ K)
    (hn : 1 < N) (f : S → Pick ι) : |pairedCoeff H (Real.log N)⁻¹ f| ≤ K^2 := by
  rw [pairedCoeff,abs_mul,sq]
  have b (d : Bool) := coeff_bound h hn (side (underlying S) f d)
    (fun i => allocated_pos (underlying_prime S) _ i)
  exact mul_le_mul (b false) (b true) (abs_nonneg _) ((abs_nonneg _).trans (b false))

theorem paired_size {H : (ι → ℝ) → ℝ} (h : narrow H s) (hn : 1 < N)
    (f : S → Pick ι) (hf : pairedCoeff H (Real.log N)⁻¹ f ≠ 0) :
    jointMod (underlying S) f ∈ Icc 1 ⌊(N:ℝ)^(2*s)⌋₊ := by
  have p (b : Bool) (i : ι) : 0 < side (underlying S) f b i :=
    allocated_pos (underlying_prime S) _ _
  have a := Nat.le_of_dvd (Nat.mul_pos (prod_pos (fun i _ => p false i))
    (prod_pos (fun i _ => p true i))) (joint_dvd f)
  refine mem_Icc.mpr ⟨joint_pos (underlying_prime S) f, Nat.le_floor ?_⟩
  apply le_trans (Nat.cast_le.mpr a)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_prod,two_mul,Real.rpow_add (by positivity : (0:ℝ)<N)]
  exact mul_le_mul (narrow_prod h hn _ (p false) (left_ne_zero_of_mul hf))
    (narrow_prod h hn _ (p true) (right_ne_zero_of_mul hf)) (by positivity) (by positivity)
end
end LargeGaps
