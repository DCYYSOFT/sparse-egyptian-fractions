import Explicit.OscTotal
import Explicit.OffFiber
import Explicit.TwoTotal
namespace Explicit
open Real LargeGaps Finset Distribution Explicit.Oscillation
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w N : ℕ} (S : Finset (Above w))
theorem twin_size {F G : (ι → ℝ) → ℝ} {s t : ℝ} (b : narrow F s) (c : narrow G t)
    (hn : 1 < N) (f : S → Pick ι) (hf : twin S F G N f ≠ 0) :
    (jointMod (underlying S) f:ℝ) ≤ (N:ℝ)^(s+t) := by
  have p (v : Bool) (i : ι) : 0 < side (underlying S) f v i :=
    allocated_pos (underlying_prime S) _ _
  have a := Nat.le_of_dvd (Nat.mul_pos (prod_pos (fun i _ => p false i))
    (prod_pos (fun i _ => p true i))) (joint_dvd f)
  apply le_trans (Nat.cast_le.mpr a)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_prod,Real.rpow_add (by positivity : (0:ℝ)<N)]
  exact mul_le_mul (narrow_prod b hn _ (p false) (left_ne_zero_of_mul hf))
    (narrow_prod c hn _ (p true) (right_ne_zero_of_mul hf)) (by positivity) (by positivity)

namespace Design
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
theorem osc_mass (m : onset H ≤ M) :
    ∑ f : S → Pick (Fin (H-2)), |twin S (D.sectionAt l e) (D.sectionAt l e) (scale M) f| ≤
      (scale M:ℝ)^(2*delta+tinyPower/2) := by
  have h := D.large
  have n : 1 < scale M := by have := (onset_room h m).1;omega
  have y : 1 ≤ (scale M:ℝ) := by exact_mod_cast n.le
  have u : delta ≤ 1 := by norm_num [delta]
  apply (two_total S _ _ (D.section_bound l e) (D.section_bound l e)
    (D.section_narrow l e) (D.section_narrow l e) u u n).trans
  rw [Fintype.card_fin,← two_mul,rpow_add (scale_pos h m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (log_absorb h m le_rfl ?_).trans
    ((absorb h m).trans (rpow_le_rpow_of_exponent_le y (by norm_num [tinyPower])))
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have b : (↑(2*(H-2)):ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le H 2)
  exact b.trans ((by nlinarith : 2*(H:ℝ) ≤ (H:ℝ)^2).trans
    (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 80)))
end Design
end
end Explicit
