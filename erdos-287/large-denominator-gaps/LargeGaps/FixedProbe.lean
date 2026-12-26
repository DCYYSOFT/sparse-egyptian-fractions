import LargeGaps.ThetaAbel
import LargeGaps.CharMean
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap Topology
noncomputable section

theorem fixed_probe (ψ : 𝓢(ℝ,ℂ)) (X : ℕ → ℕ) (w : ∀ᶠ N : ℕ in atTop, WindowRange ψ N (X N))
    (x : PrimitiveChar) (ne : x.χ ≠ 1) :
    Tendsto (fun N => ‖primeProbe ψ N (X N) x‖ / (X N*logSize (X N))) atTop (𝓝 0) := by
  obtain ⟨C,cp,f⟩ := probe_factor_bound ψ
  rw [Metric.tendsto_nhds]
  intro ε ep
  let δ := ε/(4*C)
  have dp : 0 < δ := by unfold δ; positivity
  have u : ∀ᶠ n : ℕ in atTop, ‖x.theta n‖ ≤ δ*n := by
    have t := (x.theta_zero ne).norm
    rw [norm_zero] at t
    filter_upwards [t.eventually (gt_mem_nhds dp),eventually_gt_atTop 0] with n h p
    rw [norm_div,Complex.norm_natCast,div_lt_iff₀ (by positivity)] at h
    exact h.le
  obtain ⟨Q,q⟩ := eventually_atTop.mp u
  filter_upwards [w,eventually_ge_atTop ((Q+1)^2)] with N h big
  have xp := h.pos.trans_le h.le
  have qx := big.trans h.le
  have l := zero_lt_one.trans_le (logSize_one (X N))
  obtain ⟨a,b⟩ := f N (X N) xp
  let F := probeFactor ψ N
  have v (k : ℕ) (m : k ∈ Ico 1 (X N)) :
      ‖(F (k+1)-F k)*x.theta k‖ ≤ C*logSize (X N)*δ := by
    by_cases g : Q ≤ k
    · rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (q k g) (norm_nonneg _)).trans
      rw [mul_comm δ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (b k m) dp.le
    have z (j : ℕ) (jp : 0 < j) (ju : j ≤ Q+1) : F j = 0 := by
      unfold F probeFactor
      rw [h.low j ((Nat.pow_le_pow_left ju _).trans qx) jp,zero_mul]
    rw [z (k+1) (by omega) (by omega),z k (mem_Ico.mp m).1 (by omega),
      sub_zero,zero_mul,norm_zero]
    positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity),
    theta_abel]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [norm_mul]
  have y : Q ≤ X N := le_trans (by nlinarith : Q ≤ (Q+1)^2) qx
  apply lt_of_le_of_lt (add_le_add (mul_le_mul a (q _ y) (norm_nonneg _) (by positivity))
    ((norm_sum_le _ _).trans (sum_le_sum v)))
  rw [sum_const,nsmul_eq_mul]
  have c : ((Ico 1 (X N)).card:ℝ) ≤ X N := by simp
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right c
    (by positivity : 0 ≤ C*logSize (X N)*δ)))
  have e : 4*C*δ = ε := by unfold δ; field_simp
  nlinarith only [congrArg (fun t : ℝ => t*(X N*logSize (X N))) e,
    show 0 < C*δ*X N*logSize (X N) by positivity]

theorem weighted_characters (ψ : 𝓢(ℝ,ℂ)) (X : ℕ → ℕ)
    (w : ∀ᶠ N : ℕ in atTop, WindowRange ψ N (X N))
    {B ε : ℝ} (hb : 1 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ I : Finset PrimitiveChar, (∀ x ∈ I, x.q^200 ≤ X N ∧ x.χ ≠ 1) →
      (∑ x ∈ I, charCost B x * ‖primeProbe ψ N (X N) x‖) ≤ ε*(X N*logSize (X N)) :=
  char_mean ψ X w (fixed_probe ψ X w) hb he
end
end LargeGaps
