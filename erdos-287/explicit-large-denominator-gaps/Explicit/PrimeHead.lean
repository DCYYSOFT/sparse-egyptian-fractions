import Explicit.PrimeSpan
namespace Explicit.Distribution
open Real LargeGaps Perron Finset
noncomputable section
variable {H M p : ℕ} {l u : ℝ}

theorem span_saving (h : 10000 ≤ H) (m : onset H ≤ M) :
    2 * exp ((H:ℝ)^6) * exp (-Y (scale M)/3) ≤ exp (-Y (scale M)/4) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have z := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H)
    (by decide : 6 ≤ 100)).trans (Z_room h m).1
  have a := one_le_pow₀ (show (1:ℝ) ≤ H by linarith) (n := 6)
  have f := mul_le_mul_of_nonneg_right r (le_trans (by linarith : (0:ℝ) ≤ (H:ℝ)^6) z)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right exp_one_gt_two.le
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [z,a,f,head_room h m]

def primeInterval (x : PrimitiveChar) (l u : ℝ) := primeSum x.χ u - primeSum x.χ l

theorem prime_head (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (s : Span H (scale M) l u) (I : Finset PrimitiveChar)
    (w : ∀ x ∈ I, p.Coprime x.q ∧ x.χ ≠ 1 ∧ (x.q:ℝ) ≤ exp (Z (scale M))) :
    ∑ x ∈ I, conductorWeight H x.q * ‖primeInterval x l u‖ ≤ scale M * exp (-Y (scale M)/5) := by
  refine head_small h m I (fun x t => (w x t).2.2) _ ?_
  intro x t
  obtain ⟨c,e,v⟩ := w x t
  let _ : NeZero x.q := ⟨x.pos.ne'⟩
  have r : x.q ≠ 1 := by
    intro a
    exact e (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
      ((show x.χ.conductor = x.q from x.prim).trans a))
  have j : 0 ≤ Z (scale M) := rpow_nonneg (log_natCast_nonneg _) _
  have g (T : ℝ) (a : l ≤ T) (b : T ≤ u) :
      ‖primeSum x.χ T‖ ≤ scale M * exp ((H:ℝ)^6) * exp (-Y (scale M)/3) := by
    obtain ⟨i,k⟩ := s.scope h m a b
    have y := theta_uniform h m d x c (v.trans (exp_le_exp.mpr (by linarith))) i k
    rw [ite_eq_right r,sub_zero] at y
    exact y.trans (mul_le_mul_of_nonneg_right (b.trans s.hi) (exp_pos _).le)
  refine (norm_sub_le _ _).trans ((add_le_add (g u s.ord le_rfl) (g l le_rfl s.ord)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (span_saving h m) (Nat.cast_nonneg (α := ℝ) (scale M))]
end
end Explicit.Distribution
