import Explicit.SheetBound
import Explicit.ProductRow
namespace Explicit
open Real LargeGaps Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ} {N : ℕ}

theorem coeff_total (F : (ι → ℝ) → ℝ) (g : ∀ x, (∀ i, 0 ≤ x i) → |F x| ≤ 1)
    (b : narrow F s) (u : s ≤ 1) (h : 1 < N) (S : Finset (ι → ℕ))
    (q : ∀ x ∈ S, ∀ i, 0 < x i) :
    ∑ x ∈ S, |realCoeff F (log N)⁻¹ x| ≤ (N:ℝ)^s * (1+log N)^Fintype.card ι := by
  classical
  let V := S.filter fun x => realCoeff F (log N)⁻¹ x ≠ 0
  have n : (1:ℝ) < N := by exact_mod_cast h
  have z (x) (m : x ∈ V) := narrow_prod b h x (q x (mem_filter.mp m).1) (mem_filter.mp m).2
  have r : V ⊆ Fintype.piFinset fun _ : ι => Icc 1 N := by
    intro x m
    have a := q x (mem_filter.mp m).1
    apply Fintype.mem_piFinset.mpr
    intro i
    have d := Nat.le_of_dvd (prod_pos fun i _ => a i) (dvd_prod_of_mem x (mem_univ i))
    have e := (z x m).trans ((rpow_le_rpow_of_exponent_le n.le u).trans_eq (rpow_one _))
    rw [← Nat.cast_prod] at e
    exact mem_Icc.mpr ⟨a i,d.trans (Nat.cast_le.mp e)⟩
  have y : ∑ i ∈ Icc 1 N, (1:ℝ)/i ≤ 1+log N := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      using harmonic_le_one_add_log N
  rw [← sum_subset (filter_subset (fun x => realCoeff F (log N)⁻¹ x ≠ 0) S)
    (fun x a t => abs_eq_zero.mpr (Classical.byContradiction fun j => t (mem_filter.mpr ⟨a,j⟩)))]
  trans (N:ℝ)^s * ∑ x ∈ V, ∏ i, (1:ℝ)/x i
  · rw [mul_sum]
    refine sum_le_sum fun x m => (coeff_bound g h x (q x (mem_filter.mp m).1)).trans ?_
    rw [prod_div_distrib,prod_const_one,← mul_div_assoc,mul_one]
    exact (one_le_div (prod_pos fun i _ => Nat.cast_pos.mpr (q x (mem_filter.mp m).1 i))).mpr (z x m)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg r (fun _ _ _ => prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [← prod_univ_sum (fun _ : ι => Icc 1 N) (fun _ i => (1:ℝ)/i),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) y _
end
end Explicit
