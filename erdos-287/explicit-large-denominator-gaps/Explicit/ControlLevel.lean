import Explicit.ControlTheta
namespace Explicit.Design
open Geometry LargeGaps Real Filter Mark Finset Distribution
noncomputable section
variable {k H p M N q B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (w : ShortChoice)
abbrev ControlIndex (H : ℕ) := Fin (H-2) ⊕ Fin 1
abbrev Assign (B q : ℕ) := ↥(D.controlPool B q) → Pick (ControlIndex H)
def controlCoeff (N : ℕ) (f : D.Assign B q) :=
  twin (D.controlPool B q) (D.sheet l e w.leftLine) (D.sheet l e w.rightLine) N f
def controlJoint (f : D.Assign B q) := jointMod (underlying (D.controlPool B q)) f
def controlLevels (N : ℕ) := Icc 1 ⌊(N:ℝ)^(0.4999998:ℝ)⌋₊

theorem control_coeff_bound (h : 1 < N) (f : D.Assign B q) :
    |D.controlCoeff l e w N f| ≤ 1 := by
  rw [controlCoeff,twin,abs_mul]
  have a (R : Fin 1 → RampData) (d : Bool) := coeff_bound (D.sheet_bound l e R) h
    (side (underlying _) f d) (fun _ => allocated_pos (underlying_prime _) _ _)
  exact (mul_le_mul (a w.leftLine false) (a w.rightLine true) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem control_level (h : 1 < N) (u : q ∈ w.markSet N) (f : D.Assign B q)
    (v : D.controlCoeff l e w N f ≠ 0) :
    D.controlJoint f*q ∈ controlLevels N := by
  have y : (1:ℝ) < N := by exact_mod_cast h
  have a : 0 < q ∧ (q:ℝ) ≤ (N:ℝ)^w.top := by
    rcases w.mark_data (log_pos y) u with ⟨rfl,g⟩|⟨b,_,_,_,t⟩
    · simp [g]
    refine ⟨b.pos,?_⟩
    rw [rpow_def_of_pos (by positivity),← log_le_iff_le_exp (by exact_mod_cast b.pos : (0:ℝ)<q),
      mul_comm]
    exact (div_le_iff₀ (log_pos y)).mp t
  refine mem_Icc.mpr ⟨Nat.mul_pos (joint_pos (underlying_prime _) f) a.1,Nat.le_floor ?_⟩
  have z (d : Bool) (j : ControlIndex H) : 0 < side (underlying _) f d j :=
    allocated_pos (underlying_prime _) _ _
  have t := Nat.le_of_dvd (Nat.mul_pos (prod_pos (fun i _ => z false i))
    (prod_pos (fun i _ => z true i))) (joint_dvd f)
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le y.le w.control_radius)
  rw [Nat.cast_mul,rpow_add (by positivity : (0:ℝ)<N)]
  refine mul_le_mul ((Nat.cast_le.mpr t).trans ?_) a.2 (by positivity) (by positivity)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_prod,rpow_add (by positivity : (0:ℝ)<N)]
  unfold controlCoeff twin at v
  exact mul_le_mul (narrow_prod (D.sheet_narrow l e _) h _ (z false) (left_ne_zero_of_mul v))
    (narrow_prod (D.sheet_narrow l e _) h _ (z true) (right_ne_zero_of_mul v))
    (by positivity) (by positivity)
end
end Explicit.Design
