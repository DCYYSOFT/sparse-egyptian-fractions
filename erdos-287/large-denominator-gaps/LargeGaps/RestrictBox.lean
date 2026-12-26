import LargeGaps.SectionMass
namespace LargeGaps
open Finset
noncomputable section
variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η] {J : ℕ} {a : ℝ}

def splitBox (e : ι ⊕ κ ≃ η) (p : η → Fin J) : Σ _ : ι → Fin J, κ → Fin J :=
  ⟨fun i => p (e (.inl i)),fun j => p (e (.inr j))⟩

theorem split_width (e : ι ⊕ κ ≃ η) (p : η → Fin J) :
    boxWidth p = boxWidth (splitBox e p).1 + boxWidth (splitBox e p).2 := by
  rw [boxWidth,← e.sum_comp (fun i => binWidth (p i)),Fintype.sum_sum_type]
  rfl

theorem split_injective (e : ι ⊕ κ ≃ η) : Function.Injective (splitBox (J := J) e) := by
  intro p q h
  have a := congrArg Sigma.fst h
  have b := congrArg (fun u : Σ _ : ι → Fin J, κ → Fin J => u.2) h
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl l => exact congrFun a l
  | inr r => exact congrFun b r

theorem split_surjective (e : ι ⊕ κ ≃ η) : Function.Surjective (splitBox (J := J) e) := by
  rintro ⟨p,q⟩
  refine ⟨fun i => Sum.elim p q (e.symm i),?_⟩
  simp [splitBox]

omit [Fintype ι] in
theorem box_at_zero (ha : 0 < a) (p : ι → Fin J) (i : ι) : (boxLine ha p i).f 0 = 1 :=
  shelf_core (by positivity) (by rw [abs_zero]; positivity)

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

theorem split_member (e : ι ⊕ κ ≃ η) (p : η → Fin J) (T : ℝ) :
    splitBox e p ∈ projected ι κ J T ↔ p ∈ boxes η J T := by
  simp only [projected,mem_sigma,mem_univ,true_and,completions,boxes,mem_filter]
  rw [split_width e p,le_sub_iff_add_le,add_comm]

theorem restrict_box (ha : 0 < a) (J : ℕ) (T : ℝ) (e : ι ⊕ κ ≃ η)
    (r : η → ℝ) (h : ∀ j, r (e (.inr j)) = 0) :
    tensorSum (boxes η J T) (boxLine ha) r =
      tensorSum (projected ι κ J T) (sectionLine ha) (fun i => r (e (.inl i))) := by
  unfold tensorSum
  apply sum_bij (fun p _ => splitBox e p)
  · exact fun p hp => (split_member e p T).mpr hp
  · exact fun _ _ _ _ eq => split_injective e eq
  · intro q hq
    obtain ⟨p,rfl⟩ := split_surjective e q
    exact ⟨p,(split_member e p T).mp hq,rfl⟩
  · intro p _
    rw [← e.prod_comp (fun i => (boxLine ha p i).f (r i)),Fintype.prod_sum_type]
    simp only [h,box_at_zero,prod_const_one,mul_one]
    rfl
end
end LargeGaps
