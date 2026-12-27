import Explicit.LayerSupport
namespace Explicit.Mark
open Real Finset Products
noncomputable section
variable (g : Mesh) (j : ℕ) (Φ : (Entry → ℝ) → ℝ)
variable {N n d : ℕ} {B : ℝ}

def boxLayer (N d n : ℕ) :=
  (∑ x : Fin d → g.cells, boxValue g j Φ x * coeff (g.box N x) n) / d.factorial

def boxTotal (N n : ℕ) := ∑ d ∈ Icc 2 (2*10^70), boxLayer g j Φ N d n

theorem box_bound (v : 0 < log N) (b : 0 ≤ B)
    (h : ∀ x : Fin d → g.cells, |boxValue g j Φ x| ≤ B) (n : ℕ) :
    |boxLayer g j Φ N d n| ≤ B := by
  rw [boxLayer,abs_div,abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos d) : (0:ℝ) < _),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  trans ∑ x : Fin d → g.cells, B*coeff (g.box N x) n
  · refine sum_le_sum fun x _ => ?_
    rw [abs_mul,abs_of_nonneg (coeff_nn _ _)]
    exact mul_le_mul_of_nonneg_right (h x) (coeff_nn _ _)
  rw [← mul_sum,g.box_sum v]
  exact mul_le_mul_of_nonneg_left ((coeff_bound _ _).trans_eq (by simp [layers])) b

theorem total_bound (v : 0 < log N) (b : 0 ≤ B)
    (h : ∀ d ≤ 2*10^70, ∀ x : Fin d → g.cells, |boxValue g j Φ x| ≤ B) (n : ℕ) :
    |boxTotal g j Φ N n| ≤ 2*10^70*B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d i =>
    box_bound g j Φ v b (h d (mem_Icc.mp i).2) n)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Icc 2 (2*10^70:ℕ)).card ≤
    2*10^70 by rw [Nat.card_Icc];omega)) b

set_option maxRecDepth 8192 in
theorem total_zero (v : 0 < log N) (r : ¬rough N n) : boxTotal g j Φ N n = 0 := by
  refine sum_eq_zero fun d _ => ?_
  unfold boxLayer
  rw [sum_eq_zero,zero_div]
  intro x _
  exact mul_eq_zero_of_right _ (by_contradiction fun e => r (box_rough g v x e))
end
end Explicit.Mark
