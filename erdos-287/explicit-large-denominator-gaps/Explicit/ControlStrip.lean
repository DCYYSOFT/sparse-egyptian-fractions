import Explicit.ControlRestrict
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p N q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)

theorem control_strip (n : ℕ) (R : Fin 1 → RampData) (v : 0 < log N)
    (u : q = 1 ∨ q.Prime ∧ (R 0).edge < coord N q) :
    LargeGaps.sieveSum (D.controlPull e q n) (D.sheet l e R) (log N)⁻¹ =
      LargeGaps.sieveSum (D.pulled (controlMap e) n) (D.sheet l e R) (log N)⁻¹ := by
  rcases u with rfl|⟨a,b⟩
  · rw [D.control_pull_one]
  have x (j) : 0 < D.pulled (controlMap e) n j := strip_positive _ _
  have y (j) : 0 < D.controlPull e q n j := by
    unfold controlPull forcedPull
    split <;> exact strip_positive _ _
  have z (j) : D.controlPull e q n j ∣ D.pulled (controlMap e) n j := by
    unfold controlPull forcedPull
    split
    · exact strip_dvd _ _
    · exact dvd_refl _
  unfold LargeGaps.sieveSum
  apply sum_subset
  · intro d t
    exact (mem_squareTuples x).mpr fun j =>
      ⟨(((mem_squareTuples y).mp t j).1.trans (z j)),((mem_squareTuples y).mp t j).2⟩
  intro d t g
  have f := (mem_squareTuples x).mp t
  have m : q ∣ d (.inr 0) := by
    by_contra r
    apply g
    refine (mem_squareTuples y).mpr fun j => ⟨?_,(f j).2⟩
    cases j with
    | inl j => exact (f (.inl j)).1
    | inr j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (strip_iff (x (.inr 0)).ne' (f (.inr 0)).2).mpr
        ⟨(f _).1,(a.coprime_iff_not_dvd.mpr r).symm⟩
  have c := log_le_log (by exact_mod_cast a.pos : (0:ℝ)<q)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (f _).1 (x _)) m))
  rw [realCoeff,sheet,Fin.prod_univ_one,RampData.shape,inv_mul_eq_div,
    ramp_empty (R 0).valid,mul_zero,mul_zero]
  exact (b.le.trans (div_le_div_of_nonneg_right c v.le)).trans
    (le_mul_of_one_le_left (div_nonneg (log_natCast_nonneg _) v.le) (R 0).base)
end
end Explicit.Design
