import Explicit.PairGrid
namespace Explicit.Design
open Real Geometry Products Finset Mark Distribution
noncomputable section
variable {k H p M d : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b) (w : ShortChoice) (g : Mesh)

def against (V : ℕ → ℝ) :=
  D.pairAvg l m h (fun n => V (D.F n a)*w.test D (scale M) b n)

def Rectangles (C : ℝ) : Prop :=
  ∀ {d : ℕ} (x : Fin d → g.cells), 2 ≤ d → d ≤ 2*10^70 →
  |D.against l m h w (coeff (g.box (scale M) x)) - C*g.volumeBox x| ≤
    1000*(3/√(log (scale M)))

variable (o : Observable) {C : ℝ}
theorem pair_layer (d : ℕ) :
    D.against l m h w (boxLayer g (1000*H) o.eval (scale M) d) =
      (∑ x : Fin d → g.cells, boxValue g (1000*H) o.eval x *
        D.against l m h w (coeff (g.box (scale M) x))) / d.factorial := by
  unfold against pairAvg Weights.raw boxLayer
  simp_rw [div_mul_eq_mul_div,← mul_div_assoc,← sum_div,sum_mul,mul_sum]
  rw [sum_comm,div_right_comm]
  congr 2
  exact sum_congr rfl fun x _ => sum_congr rfl fun n _ => by ring

theorem pair_layer_error (r : D.Rectangles l m h w g C) (lo : 2 ≤ d) (hi : d ≤ 2*10^70) :
    |D.against l m h w (boxLayer g (1000*H) o.eval (scale M) d) -
      C * o.layerVolume g (1000*H) d| ≤
      Fintype.card (Fin d → g.cells) * (exp (10^74)*(1000*(3/√(log (scale M))))) := by
  rw [pair_layer,Observable.layerVolume,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos d) : (0:ℝ) < _)]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos d)).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => exp (10^74)*(1000*(3/√(log (scale M))))) ?_).trans_eq ?_)
  · intro x _
    rw [mul_left_comm C,← mul_sub,abs_mul]
    exact mul_le_mul (o.cell_size g (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) hi x)
      (r x lo hi) (abs_nonneg _) (exp_pos _).le
  · rw [sum_const,nsmul_eq_mul,card_univ]
end
end Explicit.Design
