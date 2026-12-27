import Explicit.BandArea
import Explicit.BandRoom
import LargeGaps.FlagAP
namespace Explicit.Design
open Real Smoothing MeasureTheory
open scoped SchwartzMap
noncomputable section
variable {k H p : ℕ} (D : Design k H p)

structure PairWindow (up : Bool) where
  f : 𝓢(ℝ,ℂ)
  decay : LargeGaps.Effective.WindowBound f (exp ((H:ℝ)^10))
  cycle : ∀ N : ℕ, 0 < N → LargeGaps.Route.inCycle f N N
  range : ∀ x, 0 ≤ (f x).re ∧ (f x).re ≤ 1
  area : |(∫ x : ℝ, f x).re-D.width| ≤ 2*D.margin
  cover : up = true → ∀ x ∈ Set.Ioc D.start D.stop, (f x).re = 1
  inner : up = false → ∀ x, f x ≠ 0 → x ∈ Set.Ioc D.start D.stop

def pairWindow (up : Bool) : D.PairWindow up := by
  let a := if up then D.start else D.start+D.margin
  let b := if up then D.stop else D.stop-D.margin
  obtain ⟨t,h,l,u⟩ := D.margin_room
  unfold width at h
  have r : a ≤ b ∧ 0 ≤ a-D.margin ∧ b+D.margin ≤ 1 := by
    unfold a b; split <;> refine ⟨by linarith,by linarith,by linarith⟩
  have ex := band_window t r.1 r.2.1 r.2.2 (exp_pos _) D.margin_cost
  let f := Classical.choose ex
  obtain ⟨e,w⟩ := Classical.choose_spec ex
  have s (x) (nz : f x ≠ 0) := band_supp t r.1 (x := x)
    (fun z => nz (by simp [f,e x,z]))
  refine ⟨f,w,?_,?_,?_,?_,?_⟩
  · intro N hn n nz
    obtain ⟨y,z⟩ := s _ nz
    have np : 0 < (N:ℝ) := by positivity
    have j := (lt_div_iff₀ np).mp (r.2.1.trans_lt y)
    have v := (div_le_iff₀ np).mp (z.le.trans r.2.2)
    rw [zero_mul] at j
    rw [one_mul] at v
    exact ⟨by exact_mod_cast j,by exact_mod_cast v⟩
  · intro x
    rw [show f x = _ from e x,Complex.ofReal_re]
    exact band_range t r.1 x
  · obtain ⟨i,j⟩ := band_area t r.1 f e
    rw [abs_le,width]
    unfold a b at i j
    cases up <;> simp only [Bool.false_eq_true,↓reduceIte] at i j <;> constructor <;> linarith
  · intro g x hx
    rw [show f x = _ from e x,Complex.ofReal_re]
    apply band_one t
    simpa [a,b,g] using (show x ∈ Set.Icc D.start D.stop from ⟨hx.1.le,hx.2⟩)
  · intro g x hx
    have j := s x hx
    simp [a,b,g] at j
    exact ⟨j.1,j.2.le⟩
end
end Explicit.Design
