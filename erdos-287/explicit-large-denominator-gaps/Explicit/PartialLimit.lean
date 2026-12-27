import Explicit.TailAbel
namespace Explicit.Distribution
open Finset Real Filter DirichletCharacter
open scoped Topology
noncomputable section
variable {q X : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem partial_limit (χ : DirichletCharacter ℂ q) {s : ℝ} (h : 1 < s) :
    Tendsto (fun B => partialReal χ B s) atTop (𝓝 (χ.LFunction s).re) := by
  let f : ℕ → ℂ := fun n => χ (n:ZMod q)
  have a : 1 < (s:ℂ).re := h
  have t : Summable (LSeries.term f s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => χ.norm_le_one _) a
  rw [LFunction_eq_LSeries χ a]
  refine (Complex.continuous_re.continuousAt.tendsto.comp
    (t.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).congr ?_
  intro B
  simp only [Function.comp_apply,Complex.re_sum]
  rw [← sum_range_add_sum_Ico _ (Nat.le_add_left 1 B)]
  simp only [sum_range_one,LSeries.term_zero,Complex.zero_re,zero_add]
  rw [show Ico 1 (B+1) = Ioc 0 B by ext;simp;omega]
  apply sum_congr rfl
  intro n m
  have z := (mem_Ioc.mp m).1
  rw [LSeries.term_of_ne_zero z.ne',← Complex.ofReal_natCast,← Complex.ofReal_cpow (by positivity),
    div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_comm]
  rfl

theorem one_tail (u : χ ≠ 1) (h : 0 < X) :
    |(χ.LFunction 1).re - partialReal χ X 1| ≤ 2*q/(X:ℝ) := by
  have t : ContinuousAt (fun s : ℝ => (χ.LFunction s).re) 1 := by
    have a := (χ.differentiableAt_LFunction (↑(1:ℝ)) (.inr u)).continuousAt
    exact Complex.continuous_re.continuousAt.comp (a.comp Complex.continuous_ofReal.continuousAt)
  have v : ContinuousAt (partialReal χ X) 1 := by
    unfold partialReal
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i m
    have a := (mem_Ioc.mp m).1
    exact ((continuousAt_const.rpow continuousAt_id (Or.inl (by positivity))).inv₀
      (by simp;positivity)).mul continuousAt_const
  rw [← Complex.ofReal_one]
  apply le_of_tendsto ((t.sub v).abs.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have a : 1 < s := hs
  apply le_of_tendsto ((partial_limit χ a).sub_const (partialReal χ X s)).abs
  filter_upwards [eventually_gt_atTop X] with B b
  exact partial_tail u h b a.le
end
end Explicit.Distribution
