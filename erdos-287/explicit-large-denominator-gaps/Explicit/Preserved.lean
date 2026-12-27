import Explicit.SoftCut
import Explicit.LinearLaw
namespace Explicit.Slice
open MeasureTheory Real Finset
noncomputable section
variable {H : ℕ} (s : Slice (unitLength H) (cutoff H))
theorem extras_small {ρ : Type*} [Fintype ρ] (p : 0 < H) (l : 1940400 ≤ log H)
    (c : Fintype.card ρ ≤ 2) :
    ∀ᵐ y ∂s.extras ρ, total y ≤ 0.0001*delta := by
  have a : ∀ᵐ y ∂s.extras ρ, ∀ i : ρ, y i ≤ 1/10^84 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : ρ => s.linearLaw) i).quasiMeasurePreserving.ae (p := fun u : ℝ => u ≤ 1/10^84)
      (s.linear_ae.mono fun x m => m.2.trans (small_coordinate p l))
  filter_upwards [a] with y b
  have r := sum_le_sum (s := univ) fun i _ => b i
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  have e : (Fintype.card ρ:ℝ) ≤ 2 := by exact_mod_cast c
  unfold total delta
  linarith

def retainedPart (C : SoftCut) (n : ℕ) :=
  ∫ x, C.marginal (s.extras (Fin n)) x ^ 2 ∂s.joint (Fin (H-n))

theorem retained_bounds (C : SoftCut) (p : 0 < H) (l : 1940400 ≤ log H) {n : ℕ} (hn : n ≤ 2) :
    Concentrated (s.retainedPart C n) := by
  apply s.retain_total p l (by simp) (C.marginal_int _ _)
  filter_upwards with x
  obtain ⟨a,b⟩ := C.marginal_bounds (s.extras (Fin n)) x
  refine ⟨sq_nonneg _,by nlinarith,?_⟩
  intro h
  rw [C.marginal_flat _ (s.extras_small p l (by simpa)) h,one_pow]

def energy (C : SoftCut) (p : 0 < H) (l : 1940400 ≤ log H) {Z : ℝ} (z : 0 < Z) :
    Energy H where
  base := Z * s.D^H
  pos := mul_pos z (pow_pos s.d_pos _)
  profile := s.profile p l
  i := s.retainedPart C 0
  j := s.retainedPart C 1
  t := s.retainedPart C 2
  ci := s.retained_bounds C p l (by decide)
  cj := s.retained_bounds C p l (by decide)
  ct := s.retained_bounds C p l (by decide)
end
end Explicit.Slice
