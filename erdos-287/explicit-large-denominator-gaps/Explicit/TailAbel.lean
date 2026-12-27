import Explicit.RampError
namespace Explicit.Distribution
open Finset Real LargeGaps
noncomputable section
variable {q X B : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem tail_abel (u : χ ≠ 1) (v : X < B) (f : ℕ → ℝ)
    (a : ∀ i, 0 ≤ f i) (b : ∀ i, X < i → f (i+1) ≤ f i) :
    |∑ i ∈ Ioc X B, f i * valueRe χ i| ≤ 2*q*f (X+1) := by
  let G := fun n => ∑ i ∈ range n, valueRe χ i
  have t := sum_Ioc_by_parts f (valueRe χ) v
  simp only [smul_eq_mul] at t
  have e (i n : ℕ) : |f i * G n| ≤ f i*q := by
    rw [abs_mul,abs_of_nonneg (a _)]
    exact mul_le_mul_of_nonneg_left (re_prefix u n) (a i)
  have d : ∑ i ∈ Ioc X (B-1), |(f (i+1)-f i)*G (i+1)| ≤ (f (X+1)-f B)*q := by
    rw [show Ioc X (B-1) = Ico (X+1) B by ext; simp;omega,
      ← neg_sub (f B),← sum_Ico_sub f v,← sum_neg_distrib,sum_mul]
    apply sum_le_sum
    intro i m
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (b i (mem_Ico.mp m).1))]
    exact mul_le_mul_of_nonneg_left (re_prefix u _) (by linarith [b i (mem_Ico.mp m).1])
  rw [t]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (e B _) (e (X+1) _))) ((abs_sum_le_sum_abs _ _).trans d)).trans ?_)
  exact le_of_eq (by ring)

def partialReal (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℝ) :=
  ∑ n ∈ Ioc 0 X, ((n:ℝ)^s)⁻¹ * valueRe χ n

theorem partial_tail (u : χ ≠ 1) (h : 0 < X) (v : X < B) {s : ℝ} (a : 1 ≤ s) :
    |partialReal χ B s - partialReal χ X s| ≤ 2*q/(X:ℝ) := by
  rw [partialReal,partialReal,← sum_Ioc_consecutive _ (Nat.zero_le X) v.le,add_sub_cancel_left]
  have c : (0:ℝ) ≤ s := by linarith
  refine (tail_abel u v (fun n => ((n:ℝ)^s)⁻¹) (fun _ => by positivity) ?_).trans ?_
  · intro i w
    apply inv_anti₀ (by have := h.trans w; positivity)
    exact rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ i) c
  · rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    refine (Nat.cast_le.mpr (Nat.le_succ X)).trans ?_
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_pos X : (1:ℝ) ≤ ↑(X+1)) a
end
end Explicit.Distribution
