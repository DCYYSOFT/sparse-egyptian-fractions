import LargeGaps.ResiduePhase
namespace LargeGaps.Lines.Screen
open Finset Filter
open scoped Classical ComplexConjugate
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w c A : ℕ} {L : Lines ι} (sc : L.Screen w c)
    {s : ℝ}

theorem phase_estimate (hw : 12 * Fintype.card ι ≤ w) (ap : 0 < A) (aw : A ≤ w)
    (B : ℕ) (S : Finset κ) (f : κ → ι → SmoothLine)
    (hs : s ≤ 2) (h : narrow (tensorSum S f) s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ x : PrimitiveChar,
      ‖∑ a : cutoff w (N^2) → Pick ι, sc.residuePhase A B x a *
        signedPiece (tensorSum S f) (Real.log N)⁻¹ a‖ ≤
          charCost (phaseBase ι) x * ((Real.log N)⁻¹^Fintype.card ι * K) := by
  obtain ⟨K,k,v⟩ := forced_log hw S f hs h
  have m := Nat.mul_pos ap (modulus_pos w)
  refine ⟨↑(A*modulus w) * K,by positivity,?_⟩
  filter_upwards [v,eventually_gt_atTop 1] with N u n x
  have lp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast n)
  let T := cutoff w (N^2)
  have b (a : T → Pick ι) : ‖sc.residuePhase A B x a‖ ≤ 1 := by
    unfold residuePhase
    split
    · rw [RCLike.norm_conj]
      exact x.bound _
    · simp
  have d (a : T → Pick ι) (z : sc.residuePhase A B x a ≠ 0) :
      x.q ∣ A * modulus w * jointMod (underlying T) a := by
    by_contra e
    exact z (by simp [residuePhase,e])
  have co (p : T) : (A * modulus w).Coprime (underlying T p) :=
    Nat.Coprime.mul_left (p.val.property.1.coprime_iff_not_dvd.mpr
      (fun l => (Nat.le_of_dvd ap l).not_gt (aw.trans_lt p.val.property.2))).symm (away_modulus p.val)
  by_cases e : ∃ a : T → Pick ι, sc.residuePhase A B x a ≠ 0
  · obtain ⟨a,z⟩ := e
    refine (phase_group (part_sub T x.q) _ _ (by positivity) b
      (fun j y => forced_active j co (d j y))
      (fun j _ l => sc.phase_same A B x j l) (u _ (part_sub T x.q))).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right (part_cost x m a (d a z)) (by positivity))
    exact le_of_eq (by ring)
  · rw [sum_eq_zero (fun j _ => mul_eq_zero_of_left (of_not_not (fun z => e ⟨j,z⟩)) _),norm_zero]
    have p := zero_le_one.trans (phase_ge (ι := ι))
    unfold charCost
    positivity
end
end LargeGaps.Lines.Screen
