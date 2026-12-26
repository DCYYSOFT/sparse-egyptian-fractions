import LargeGaps.BandRange
import LargeGaps.BandTheta
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section
variable {a b u v : ℝ} {N D : ℕ}

theorem primeKernel_re (ψ : 𝓢(ℝ,ℂ)) (N n : ℕ) :
    (primeKernel ψ N n).re = (kernelAt ψ N n).re * Real.log n ^ 2 := by
  rw [primeKernel,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem LogBand.mass (F : LogBand a u v b) (ap : 0 < a) (au : a < u) (uv : u < v) (vb : v < b)
    (bd : b ≤ D) (np : 0 < N) :
    bandTheta u v N * Real.log (u*N) ≤ (primeMass F.ψ N (D*N)).re ∧
    (primeMass F.ψ N (D*N)).re ≤ bandTheta a b N * Real.log (b*N) := by
  have up := ap.trans au
  have vp := up.trans uv
  have bp := vp.trans vb
  let P := fun t : Finset ℕ => t.filter Nat.Prime
  let G := fun n => (kernelAt F.ψ N n).re * Real.log n ^ 2
  have pos (n : ℕ) : 0 ≤ G n := mul_nonneg (F.nn _ _) (sq_nonneg _)
  simp only [primeMass,Complex.re_sum,primeKernel_re,bandTheta,sum_mul]
  constructor
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter Nat.Prime (window_inside up vp (vb.le.trans bd) N))
      (fun n _ _ => pos n))
    apply sum_le_sum
    intro n m
    obtain ⟨l,r⟩ := (mem_window up.le vp.le).mp (mem_filter.mp m).1
    have pr := (mem_filter.mp m).2
    unfold G
    rw [F.one np pr.pos l r,one_mul,sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) l.le)
      (Real.log_nonneg (by exact_mod_cast pr.pos))
  · have eq : ∑ n ∈ P (window a b N), G n = ∑ n ∈ P (Ioc 0 (D*N)), G n := by
      apply sum_subset (filter_subset_filter _ (window_inside ap bp bd N))
      intro n m z
      have pr := (mem_filter.mp m).2
      have e : kernelAt F.ψ N n = 0 := by
        by_contra nz
        exact z (mem_filter.mpr ⟨(mem_window ap.le bp.le).mpr (F.supp np pr.pos nz),pr⟩)
      simp [G,e]
    apply le_trans eq.ge
    apply sum_le_sum
    intro n m
    have pr := (mem_filter.mp m).2
    have r := ((mem_window ap.le bp.le).mp (mem_filter.mp m).1).2
    apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (F.upper N n))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast pr.pos) r)
      (Real.log_nonneg (by exact_mod_cast pr.pos))
end
end LargeGaps
