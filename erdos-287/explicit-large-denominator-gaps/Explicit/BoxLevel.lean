import Explicit.GridRelative
namespace Explicit.Design
open Geometry Real Finset LargeGaps Distribution Products
noncomputable section
variable {k H p B d M : ℕ} (D : Design k H p)

theorem joint_squarefree (f : D.poolAt B → Pick (Fin (H-d))) : Squarefree (D.joint f) := by
  have h := Nat.squarefree_prod_primeFactors (D.joint f)
  rw [joint,joint_factors (underlying_prime _) (underlying_inj _),
    prod_image (underlying_inj _).injOn] at h
  exact h

theorem base_small (m : onset H ≤ M) (a : Label k) :
    (D.baseMod a:ℝ) ≤ exp (log (scale M)/10^70) := by
  obtain ⟨b,c,_⟩ := D.bounds a
  rw [baseMod,Nat.cast_mul]
  refine (mul_le_mul c.le b.le (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have r : (1:ℝ) ≤ H := by exact_mod_cast D.dim_pos
  linarith [pow_le_pow_right₀ r (by decide : 5 ≤ 6),power_saving D.large m,
    cutoff_floor D.large m,Z_lower D.large m]

def boxErr (a : Label k) (N : ℕ) (ws : List Window) :=
  err N p (D.baseMod a) (D.endpoint a N D.start) (D.endpoint a N D.stop) ws

theorem box_cost (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k)
    (ws : List Window) (g : ∀ w ∈ ws, valid (scale M) w)
    (lo : 2 ≤ ws.length) (hi : ws.length ≤ 2*10^70) :
    ∑ q ∈ levels (scale M), copies H q * D.boxErr a (scale M) ws q ≤
      scale M * exp (-Distribution.Z (scale M)/12) := by
  rcases ws with _|⟨w,_|⟨t,ws⟩⟩ <;> try simp at lo
  refine le_trans ?_ (product_cost D.large m c (design_span D m a)
    (g w (by simp)) (g t (by simp)) hi (D.base_pos a) _ (fun _ u => low_level D m a u))
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (err_nn _ _ _ _ _ _ _)
  unfold copies
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) H]) _
end
end Explicit.Design
