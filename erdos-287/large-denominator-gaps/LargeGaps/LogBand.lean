import LargeGaps.ProbeError
import LargeGaps.Ramp
namespace LargeGaps
open Filter Set Real
open scoped SchwartzMap ContDiff
noncomputable section
variable {a b u v : ℝ} {N n D : ℕ}

structure LogBand (a u v b : ℝ) where
  ψ : 𝓢(ℝ,ℂ)
  nn : ∀ N n, 0 ≤ (kernelAt ψ N n).re
  upper : ∀ N n, (kernelAt ψ N n).re ≤ 1
  supp : ∀ {N n : ℕ}, 0 < N → 0 < n → kernelAt ψ N n ≠ 0 → a*N < n ∧ (n:ℝ) ≤ b*N
  one : ∀ {N n : ℕ}, 0 < N → 0 < n → u*N < n → (n:ℝ) ≤ v*N → (kernelAt ψ N n).re = 1

theorem log_test_mem (ap : 0 < a) (np : 0 < N) (p : 0 < n) :
    log a < log n - log N ↔ a*N < n := by
  rw [lt_sub_iff_add_lt,← log_mul ap.ne' (by positivity),log_lt_log_iff (by positivity) (by positivity)]

def makeBand (ap : 0 < a) (au : a < u) (uv : u < v) (vb : v < b) : LogBand a u v b := by
  have up := ap.trans au
  have vp := up.trans uv
  have bp := vp.trans vb
  have l := log_lt_log ap au
  have r := log_lt_log vp vb
  let F := fun x => (1-flat (log a) (log u) x)*flat (log v) (log b) x
  have s : ContDiff ℝ ∞ F := (contDiff_const.sub (flat_smooth _ _)).mul (flat_smooth _ _)
  have z (x : ℝ) (nz : F x ≠ 0) : log a < x ∧ x ≤ log b := by
    constructor
    · by_contra! h
      exact nz (by simp [F,flat_left l h])
    · by_contra! h
      exact nz (by simp [F,flat_right r h.le])
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := log a) (b := log b))
    (show Function.support F ⊆ Icc (log a) (log b) from fun x hx => ⟨(z x hx).1.le,(z x hx).2⟩)
  have c : HasCompactSupport (fun x => (F x : ℂ)) := hc.comp_left (show Complex.ofReal 0 = 0 by simp)
  let ψ : 𝓢(ℝ,ℂ) := c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp s)
  refine ⟨ψ,?_,?_,?_,?_⟩
  · intro N n
    change 0 ≤ F _
    exact mul_nonneg (sub_nonneg.mpr (flat_range _ _ _).2) (flat_range _ _ _).1
  · intro N n
    change F _ ≤ 1
    exact (mul_le_of_le_one_left (flat_range _ _ _).1 (sub_le_self _ (flat_range _ _ _).1)).trans
      (flat_range _ _ _).2
  · intro N n np p nz
    have h := z (log n-log N) (fun m => nz (by change (F _:ℂ) = 0; rw [m,Complex.ofReal_zero]))
    exact ⟨(log_test_mem ap np p).mp h.1,le_of_not_gt (mt (log_test_mem bp np p).mpr h.2.not_gt)⟩
  · intro N n np p h j
    change F (log n-log N) = 1
    simp [F,flat_right l ((log_test_mem up np p).mpr h).le,
      flat_left r (le_of_not_gt (mt (log_test_mem vp np p).mp j.not_gt))]
end
end LargeGaps
