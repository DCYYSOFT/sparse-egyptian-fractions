import Explicit.PrimeLevel
namespace Explicit.Distribution
open Real Finset LargeGaps Design
noncomputable section
variable {H M p F k : ℕ} {l u : ℝ}

theorem ap_cost (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (s : Span H (scale M) l u) (f : 0 < F) (S : Finset ℕ)
    (v : ∀ q ∈ S, F*q ∈ Icc 1 (maxLevel (scale M))) :
    ∑ q ∈ S, copies H q * apError (scale M) p l u (F*q) ≤
      (1+log (scale M))^(8*H) * (2*(scale M*exp (-Z (scale M)/10))) := by
  have e := conductor_cost (by omega : 1 ≤ H) f S v (full (scale M) p) PrimitiveChar.q
    (fun x => ‖primeResidual x l u‖) (fun x _ => x.pos) (fun _ _ => norm_nonneg _)
  have t := level_range h m
  have g := log_le_log (Nat.cast_pos.mpr t.1) (Nat.cast_le.mpr t.2)
  exact e.trans (mul_le_mul (pow_le_pow_left₀ (by linarith [log_natCast_nonneg (maxLevel (scale M))])
    (add_le_add le_rfl g) _) (full_moment h m s d)
    (sum_nonneg fun _ _ => by unfold conductorWeight;positivity)
    (pow_nonneg (by linarith [log_natCast_nonneg (scale M)]) _))

theorem actual_discrepancy (D : Design k H p) (m : onset H ≤ M) (a : Geometry.Label k) :
    D.discrepancy a (scale M) (fun q => apError (scale M) p (D.endpoint a (scale M) D.start)
      (D.endpoint a (scale M) D.stop) (D.baseMod a*q)) := by
  intro q t _ c r g
  have v := mem_Icc.mp (low_level D m a t)
  let _ : NeZero (D.baseMod a*q) := ⟨Nat.ne_of_gt v.1⟩
  have s := design_span D m a
  have b : p.Coprime (D.baseMod a*q) := (D.slope_ext D.coprime a).mul_right c
  have e := prime_ap v.2 b g (span_mod D.large m s v.2) s.ord
  rw [show D.endpoint a (scale M) D.stop - D.endpoint a (scale M) D.start =
    D.S.slope a * (D.width*scale M) by unfold endpoint width;ring] at e
  exact e
end
end Explicit.Distribution
