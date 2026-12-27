import Explicit.MarkMass
import Explicit.BoxTransfer
namespace Explicit.Mark.ShortChoice
open Real Finset Products Geometry Distribution
noncomputable section
variable (w : ShortChoice) {N q k H p M : ℕ}

theorem mark_data (t : 0 < log N) (u : q ∈ w.markSet N) :
    (q = 1 ∧ w.top = 0) ∨
      q.Prime ∧ 1/5 < coord N q ∧ w.left < coord N q ∧
      w.right < coord N q ∧ coord N q ≤ w.top := by
  by_cases g : w.square ∨ w.j.val < 5
  · left; simpa [markSet,top,g] using u
  obtain ⟨b,c,d⟩ := (w.mark_mem t g).mp u
  obtain ⟨a,_,f⟩ := Lattice.band_data (le_of_not_gt (not_or.mp g).2)
  rw [left,ite_eq_right (not_or.mp g).1,top,ite_eq_right g]
  exact Or.inr ⟨b,a.trans_lt c,f.trans c,((supported w.j).2.1.trans_lt f).trans c,d⟩

theorem mark_scale (D : Design k H p) (m : onset H ≤ M) (c : Clear (scale M) p)
    (a : Label k) (u : q ∈ w.markSet (scale M)) (v : q ≠ 1) :
    q.Prime ∧ ¬q ∣ D.forbidden ∧ 1+log (scale M) ≤ (q:ℝ) := by
  obtain ⟨b,t,_⟩ := (w.mark_data (D.log_pos_scale m) u).resolve_left (fun g => v g.1)
  have y : (0:ℝ) < q := by exact_mod_cast b.pos
  have r := (lt_div_iff₀ (D.log_pos_scale m)).mp t
  have z : 4*Z (scale M) < log q := by
    linarith only [r,level_room D.large m,Z_lower D.large m]
  refine ⟨b,?_,(log_small D.large m).trans ((exp_le_exp.mpr (by
    linarith only [z,Z_lower D.large m])).trans_eq (exp_log y))⟩
  intro e
  rcases b.dvd_mul.mp e with d|d
  · have g : 0 < p := Nat.pos_of_ne_zero (fun j => by have := D.forbidden_pos; simp [Design.forbidden,j] at this)
    exact z.not_ge ((log_le_log y (by exact_mod_cast Nat.le_of_dvd g d)).trans c.1)
  have j := (D.bounds a).1
  have x := Nat.le_of_dvd (Nat.zero_lt_of_lt D.range_c : 0 < D.modulus) d
  have f := (log_lt_iff_lt_exp y).mpr ((Nat.cast_le.mpr x).trans_lt j)
  have g := pow_le_pow_right₀ (by exact_mod_cast D.dim_pos : (1:ℝ) ≤ H) (by decide : 5 ≤ 6)
  linarith only [g,f,z,power_saving D.large m,Z_lower D.large m]
end
end Explicit.Mark.ShortChoice
