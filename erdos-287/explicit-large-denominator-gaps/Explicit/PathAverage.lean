import Explicit.PathConfig
namespace Explicit.Design
open Geometry LargeGaps Real Finset
open Explicit.Oscillation
open scoped Classical SchwartzMap
noncomputable section
variable {k H p q B N M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i j : Fin 2)
include l in
theorem path_average {α : Type*} [Fintype α] (m : onset H ≤ M) {up : Bool} (W : D.PairWindow up)
    (g : α → ℝ) (A C : α → ℂ)
    (mass : ∑ f, |g f| ≤ (scale M:ℝ)^(2*delta+tinyPower/2))
    (rep : ∀ f, g f ≠ 0 → ∃ Y : LongConfig (scale M), Y.actual W.f = A f ∧ Y.main W.f = C f) :
    ‖(∑ f, (g f:ℂ)*A f) - ∑ f, (g f:ℂ)*C f‖ ≤ 3*(scale M:ℝ)^(1-tinyPower/2) := by
  let S := univ.filter fun f => g f ≠ 0
  have r (f : S) := rep f.val (mem_filter.mp f.property).2
  choose Y h using r
  have b : ∑ f ∈ S.attach, |g f.val| ≤ (scale M:ℝ)^(2*delta+tinyPower/2) := by
    rw [sum_attach S (fun f => |g f|)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)).trans mass
  have t := osc_total D.large l m W.f W.decay S.attach (fun f => |g f.val|) Y
    (fun _ _ => abs_nonneg _) b
  rw [← sum_sub_distrib]
  let F := fun f => (g f:ℂ)*A f - (g f:ℂ)*C f
  have z : ∑ f, F f = ∑ f ∈ S, F f := by
    symm
    apply sum_subset (subset_univ S)
    intro f _ a
    have x : g f = 0 := by simpa [S] using a
    simp [F,x]
  change ‖∑ f, F f‖ ≤ _
  rw [z,← sum_attach S F]
  apply (norm_sum_le _ _).trans
  apply le_trans _ t
  apply sum_le_sum
  intro f _
  rw [(h f).1,(h f).2]
  simp only [F,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,le_refl]
end
end Explicit.Design
