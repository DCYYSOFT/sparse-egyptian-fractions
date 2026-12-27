import Explicit.AllBoxes
namespace Explicit.Mark.Observable
open Real Finset Geometry Products Distribution
noncomputable section
variable {k H p M d : ℕ} (o : Observable) (g : Mesh) (D : Design k H p) (l : 1940400 ≤ log H)

def layerVolume (j d : ℕ) :=
  (∑ x : Fin d → g.cells, boxValue g j o.eval x * g.volumeBox x) / d.factorial

def totalVolume (j : ℕ) := ∑ d ∈ Icc 2 (2*10^70), o.layerVolume g j d

theorem raw_layer (a : Label k) (N d : ℕ) :
    let W := D.weights l N
    W.raw (fun n => boxLayer g (1000*H) o.eval N d (D.F n a)) =
      (∑ x : Fin d → g.cells, boxValue g (1000*H) o.eval x *
        W.raw (fun n => coeff (g.box N x) (D.F n a))) / d.factorial := by
  intro W
  unfold Weights.raw boxLayer
  simp_rw [← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  apply congrArg (fun y : ℝ => y / d.factorial)
  exact sum_congr rfl fun x _ => sum_congr rfl fun n _ => by ring

theorem layer_error (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k)
    (lo : 2 ≤ d) (hi : d ≤ 2*10^70) :
    let N := scale M
    |(D.weights l N).raw (fun n => boxLayer g (1000*H) o.eval N d (D.F n a))/(D.energy m l).J -
      D.common l m a * o.layerVolume g (1000*H) d| ≤
      Fintype.card (Fin d → g.cells) * (exp (10^74)*(3/√(log N))) := by
  intro N
  rw [raw_layer,layerVolume,div_right_comm,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos d) : (0:ℝ) < _)]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos d)).trans ?_
  rw [sum_div,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => exp (10^74)*(3/√(log N))) ?_).trans_eq ?_)
  · intro x _
    rw [mul_div_assoc,mul_left_comm (D.common _ _ _),← mul_sub,abs_mul]
    exact mul_le_mul (o.cell_size g (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) hi x)
      (D.box_transfer l m c a g x lo hi) (abs_nonneg _) (exp_pos _).le
  · rw [sum_const,nsmul_eq_mul,card_univ]
end
end Explicit.Mark.Observable
