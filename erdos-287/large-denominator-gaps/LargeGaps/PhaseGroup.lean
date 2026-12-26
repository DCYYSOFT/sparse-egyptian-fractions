import LargeGaps.ForcedLog
namespace LargeGaps
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {P S : Finset (Above w)}

def projectPick (h : P ⊆ S) (f : S → Pick ι) : P → Pick ι := fun p => f ⟨p.val,h p.property⟩

theorem project_iff (h : P ⊆ S) (f : S → Pick ι) (g : P → Pick ι) :
    projectPick h f = g ↔ agrees g f := by
  constructor
  · rintro rfl p m
    rfl
  · intro a
    exact funext fun p => a _ p.property

def phaseBase (ι : Type*) [Fintype ι] : ℝ := 4 * Fintype.card (Pick ι)

theorem phase_group (h : P ⊆ S) (W F : (S → Pick ι) → ℂ) {U : ℝ} (hu : 0 ≤ U)
    (b : ∀ f, ‖W f‖ ≤ 1)
    (a : ∀ f, W f ≠ 0 → ∀ p, projectPick h f p ≠ none)
    (c : ∀ f, W f ≠ 0 → ∀ j, projectPick h j = projectPick h f → W j = W f)
    (u : ∀ g : P → Pick ι, (∀ p, g p ≠ none) →
      ‖∑ f : S → Pick ι, if agrees g f then F f else 0‖ ≤ 4^P.card/(blanket P:ℝ)*U) :
    ‖∑ f, W f * F f‖ ≤ phaseBase ι ^ P.card/(blanket P:ℝ)*U := by
  let R := 4^P.card/(blanket P:ℝ)*U
  have hr : 0 ≤ R := by unfold R; positivity
  rw [← sum_fiberwise univ (projectPick (ι := ι) h)]
  apply le_trans _ (show (∑ _ : P → Pick ι, R) ≤ phaseBase ι ^ P.card/(blanket P:ℝ)*U by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,
      phaseBase,mul_pow]
    unfold R
    exact le_of_eq (by ring))
  apply norm_sum_le_of_le
  intro g _
  by_cases e : ∃ f, projectPick h f = g ∧ W f ≠ 0
  · obtain ⟨f,rfl,n⟩ := e
    rw [sum_filter]
    have eq : ∀ j, (if projectPick h j = projectPick h f then W j * F j else 0) =
        W f * (if agrees (projectPick h f) j then F j else 0) := by
      intro j
      by_cases m : projectPick h j = projectPick h f
      · simp [m,c f n j m,(project_iff h j _).mp m]
      · simp [m,mt (project_iff h j _).mpr m]
    simp_rw [eq]
    rw [← mul_sum,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b f)).trans (u _ (a f n))
  · rw [sum_eq_zero (fun j m => mul_eq_zero_of_left
      (of_not_not (fun z => e ⟨j,(mem_filter.mp m).2,z⟩)) _),norm_zero]
    exact hr
end
end LargeGaps
