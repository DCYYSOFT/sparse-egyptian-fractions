import LargeGaps.Pin
namespace LargeGaps.Design
open Finset Filter MeasureTheory Lines
open scoped Topology
noncomputable section
variable {h d : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

abbrev Order (h d : ℕ) := Fin (h-d) ⊕ Fin d ≃ Fin h

def part (d : ℕ) :=
  tensorSum (projected (Fin (h-d)) (Fin d) (scaleCount h) (reach h)) (sectionLine D.step)

def augment (e : Order h d) (v : SmoothLine) :=
  tensorSum (projected (Fin (h-d)) (Fin d) (scaleCount h) (reach h))
    (extra e (sectionLine D.step) v)

def sliceSum (e : Order h d) (N n : ℕ) :=
  sieveSum (off e (L.eval n)) (D.part d) (Real.log N)⁻¹

theorem narrow_part (d : ℕ) : narrow (D.part d) δ := by
  have u := section_narrow (ι := Fin (h-d)) (κ := Fin d) D.step (scaleCount h) (reach h)
  rw [support_spacing δ (by have := D.size; omega) D.deep] at u
  exact u

theorem pin (e : Order h d) {N n : ℕ} (hn : 1 < N) (np : 0 < n)
    {u : ℝ} (hu : 0 < u) (cut : spacing δ h * 2^scaleCount h ≤ u)
    (rough : ∀ j, Rough N u (onSet e (L.eval n) j)) :
    sieveSum (L.eval n) D.full (Real.log N)⁻¹ = D.sliceSum e N n := by
  exact pin_sieve e _ hn hu (fun i => Nat.add_pos_left (Nat.mul_pos (L.pos i) np) _)
    rough D.full (D.part d) (fun r z i => (whole_coord D.step _ _ r z i).trans cut)
    (fun r z => restrict_box D.step _ _ e r z)

theorem aug_eq (e : Order h d) (v : SmoothLine) (N n : ℕ) :
    sieveSum (L.eval n) (D.augment e v) (Real.log N)⁻¹ =
      D.sliceSum e N n * ∏ j, sieveValue N (onSet e (L.eval n) j) v.f :=
  multiply_sieve e _ N _ _ v

theorem aug_narrow (e : Order h d) (v : SmoothLine) {r : ℝ} (hv : ∀ x, r ≤ x → v.f x = 0) :
    narrow (D.augment e v) (δ+d*r) := by
  simpa only [Fintype.card_fin,augment] using extra_narrow e (D.narrow_part d) v hv

theorem aug_energy (e : Order h d) (v : SmoothLine) :
    (∫ x, mixedSum (projected (Fin (h-d)) (Fin d) (scaleCount h) (reach h))
      (extra e (sectionLine D.step) v) x ^ 2 ∂orthant (Fin h)) =
      sliced (h-d) d (scaleCount h) (spacing δ h) (reach h) * lineEnergy v ^ d := by
  rw [extra_energy,sliced_eq,Fintype.card_fin]

theorem aug_limit (e : Order h d) (v : SmoothLine) {r : ℝ} (hr : 0 < r)
    (hv : ∀ x, r ≤ x → v.f x = 0) (room : 2*(δ+d*r)<1) :
    Tendsto (fun N : ℕ => L.sumSquare D.w D.c a b (D.augment e v) N *
      Real.log N ^ h / N) atTop (𝓝 (D.base *
        (sliced (h-d) d (scaleCount h) (spacing δ h) (reach h) * lineEnergy v ^ d))) := by
  have dp := D.pos
  have u := D.screen.ordinary D.left D.room (by simpa using D.wide)
    (projected (Fin (h-d)) (Fin d) (scaleCount h) (reach h)) (extra e (sectionLine D.step) v)
    (by positivity) room (D.aug_narrow e v hv)
  rw [D.aug_energy,Fintype.card_fin,← mul_assoc] at u
  exact u
end
end LargeGaps.Design
