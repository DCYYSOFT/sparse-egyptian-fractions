import LargeGaps.DiffSigned
import LargeGaps.LossPassage
namespace LargeGaps.Design
open Filter Finset Lines
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ r C : ℝ} (D : Design L a b δ)

theorem extra_single {κ : Type*} (i : Fin h) (f : κ → Fin (h-1) → SmoothLine)
    (v : SmoothLine) (x : ℝ) (a : κ) (j : Fin h) :
    extra (single i) f (v.diff x) a j = if j = i then
      (extra (single i) f v a j).diff x else extra (single i) f v a j := by
  obtain ⟨k,rfl⟩ := (single i).surjective j
  cases k with
  | inl l =>
    have ne : single i (.inl l) ≠ i := fun e => by
      have t := (single i).injective (e.trans (single_eq i).symm)
      cases t
    simp [extra,ne]
  | inr l =>
    have e : single i (.inr l) = i := by rw [Subsingleton.elim l 0,single_eq]
    rw [ite_eq_left e]
    simp [extra]

theorem diff_main (i : Fin h) (v : SmoothLine) (hv : ∀ t, r ≤ t → v.f t = 0)
    (room : 2*(δ+r)<1) (en : ∀ x : ℝ, 0 < x → lineEnergy (v.diff x) ≤ C*x^2) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 0 < x →
      signedMean false (cutoff D.w (N^2)) (D.augment (single i) (v.diff x)) (Real.log N)⁻¹ *
        Real.log N ^ h ≤ ratio D.w h 0 * oneJ δ h * (C+1) * x^2 := by
  have p := ratio_positive (Nat.le_of_succ_le D.wide)
  have j := D.shape_ok.jpos
  have a := diff_signed (w := D.w) (by simpa using D.wide) i
    (projected (Fin (h-1)) (Fin 1) (scaleCount h) (reach h))
    (extra (single i) (sectionLine D.step) v) (mul_pos p j)
  filter_upwards [a] with N t x hx
  have s := D.aug_narrow (single i) _ (v.cut_diff hx.le hv)
  have z := t x hx _ (extra_single i (sectionLine D.step) v x) _
    (by norm_num; linarith) s
  rw [D.aug_energy,pow_one,Fintype.card_fin] at z
  have b := mul_le_mul_of_nonneg_left (en x hx) (mul_pos p j).le
  unfold augment oneJ at *
  linarith only [(abs_le.mp z).2,b]
end
end LargeGaps.Design
