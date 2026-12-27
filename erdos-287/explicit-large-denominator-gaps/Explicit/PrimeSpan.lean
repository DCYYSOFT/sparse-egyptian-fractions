import Explicit.HeadSmall
namespace Explicit.Distribution
open Real LargeGaps Finset Geometry Perron
noncomputable section
variable {k H M p N : ℕ} {l u T : ℝ}

structure Span (H N : ℕ) (l u : ℝ) : Prop where
  lo : N * exp (-((H:ℝ)^6)) ≤ l
  ord : l ≤ u
  hi : u ≤ N * exp ((H:ℝ)^6)

theorem design_span (D : Design k H p) (m : onset H ≤ M) (a : Label k) :
    Span H (scale M) (D.endpoint a (scale M) D.start) (D.endpoint a (scale M) D.stop) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast D.large
  have n : (0:ℝ) < scale M := by linarith [exp_pos ((H:ℝ)^5),(onset_room D.large m).2]
  have t : (1:ℝ) ≤ D.S.slope a := by exact_mod_cast D.S.slope_pos a
  have g := D.endpoints
  have w : exp (-((H:ℝ)^6)) ≤ D.start :=
    (exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 6)))).trans
      (g.1.trans g.2.1).le
  have v := (D.bounds a).2.2.1.trans (onset_room D.large m).2
  have c : exp ((H:ℝ)^5) + 1 ≤ exp ((H:ℝ)^6) := by
    have j : (H:ℝ)^5 + 1 ≤ (H:ℝ)^6 := by
      nlinarith [one_le_pow₀ (show (1:ℝ) ≤ H by linarith) (n := 5),
        mul_le_mul_of_nonneg_right r (show 0 ≤ (H:ℝ)^5 by positivity)]
    refine le_trans ?_ (exp_le_exp.mpr j)
    rw [exp_add]
    nlinarith [exp_one_gt_two,one_le_exp (by positivity : 0 ≤ (H:ℝ)^5)]
  constructor <;> unfold Design.endpoint
  · rw [mul_comm (scale M:ℝ)]
    refine (mul_le_mul_of_nonneg_right w n.le).trans ?_
    exact (le_mul_of_one_le_left (mul_nonneg ((exp_pos _).le.trans w) n.le) t).trans
      (le_add_of_nonneg_right (by positivity))
  · gcongr
    exact g.2.2.1.le
  · have z := mul_le_of_le_one_left n.le g.2.2.2.le
    have b := mul_le_mul (D.bounds a).2.1.le z (mul_nonneg
      ((exp_pos _).le.trans (g.1.trans (g.2.1.trans g.2.2.1)).le) n.le) (exp_pos _).le
    linarith only [b,v,mul_le_mul_of_nonneg_left c n.le]

theorem Span.scope (s : Span H (scale M) l u) (h : 10000 ≤ H) (m : onset H ≤ M)
    (a : l ≤ T) (b : T ≤ u) : 0 < T ∧ Scope (Y (scale M)) (log T) := by
  have n : (0:ℝ) < scale M := by linarith [exp_pos ((H:ℝ)^5),(onset_room h m).2]
  have t := mul_pos n (exp_pos (-((H:ℝ)^6)))
  have g := s.lo.trans a
  have e := t.trans_le g
  have i := log_le_log t g
  have j := log_le_log e (b.trans s.hi)
  rw [log_mul n.ne' (exp_pos _).ne',log_exp] at i j
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have w := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H) (by decide : 7 ≤ 16)).trans
    (frequency_room h m)
  have f := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (H:ℝ)^6)
  refine ⟨e,scope_of_range h m ?_ ?_⟩ <;> linarith [Design.log_ten h m]
end
end Explicit.Distribution
