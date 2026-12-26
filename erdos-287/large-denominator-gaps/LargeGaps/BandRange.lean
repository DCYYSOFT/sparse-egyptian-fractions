import LargeGaps.LogBand
namespace LargeGaps
open Filter Finset
noncomputable section
variable {a b u v : ℝ} {N n D : ℕ}

theorem window_inside (ap : 0 < a) (bp : 0 < b) (bd : b ≤ D) (N : ℕ) :
    window a b N ⊆ Ioc 0 (D*N) := by
  intro n m
  obtain ⟨l,r⟩ := (mem_window ap.le bp.le).mp m
  exact mem_Ioc.mpr ⟨by exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ a*N) l,
    by exact_mod_cast r.trans (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg N))⟩

theorem LogBand.range (F : LogBand a u v b) (ap : 0 < a) (dp : 0 < D) (bd : b ≤ D) :
    ∀ᶠ N : ℕ in atTop, WindowRange F.ψ N (D*N) := by
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (D/a^2))] with N np l
  have k : (D:ℝ) ≤ N*a^2 := (div_le_iff₀ (by positivity)).mp l
  refine ⟨np,Nat.le_mul_of_pos_left N dp,?_,?_⟩
  · intro n h
    by_contra z
    have p := (Nat.zero_le _).trans_lt h
    have e := (F.supp np p z).2.trans (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg N))
    exact h.not_ge (by exact_mod_cast e)
  · intro n h p
    by_contra z
    have e := (F.supp np p z).1
    have t : (n:ℝ)^2 ≤ D*N := by exact_mod_cast h
    have c : (a*N)^2 < (n:ℝ)^2 := by gcongr
    nlinarith only [c,t,mul_le_mul_of_nonneg_right k (Nat.cast_nonneg N)]
end
end LargeGaps
