import LargeGaps.PartialCharacter
import LargeGaps.Probe
import LargeGaps.Decay
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

theorem char_variation (ψ : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (N m X : ℕ), 0 < m → 0 < X → ∀ (w : ℕ → ℝ), MonotoneOn w (Set.Icc 1 X) →
      (∀ k ∈ Icc 1 X, 0 ≤ w k) →
      ‖∑ n ∈ Ioc 0 X, kernelAt ψ N (m*n) * (w n:ℂ) * χ (n:ZMod q)‖ ≤
        C*q*(1+Real.log X)*w X := by
  obtain ⟨C,hc,h⟩ := rapid ψ 0
  simp only [pow_zero,one_mul] at h
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ ne N m X mp xp w mono nn
  let y := fun k : ℕ => Real.log m + Real.log k - Real.log N
  let f := fun k : ℕ => kernelAt ψ N (m*k)*(w k:ℂ)
  let v := fun k : ℕ => C*w k+C*Real.log k*w X
  have b (k : ℕ) (p : 0 < k) : kernelAt ψ N (m*k) = ψ (y k) := by
    simp only [kernelAt,Nat.cast_mul,Real.log_mul (by positivity : (m:ℝ) ≠ 0)
      (by positivity : (k:ℝ) ≠ 0),y]
  have d (k : ℕ) (a : k ∈ Ico 1 X) : ‖f (k+1)-f k‖ ≤ v (k+1)-v k := by
    obtain ⟨p,t⟩ := mem_Ico.mp a
    have k1 : k ∈ Set.Icc 1 X := ⟨p,t.le⟩
    have k2 : k+1 ∈ Set.Icc 1 X := ⟨by omega,t⟩
    have pos := nn k (mem_Icc.mpr k1)
    have u := mono k1 k2 (by omega)
    have s := mono k1 (show X ∈ Set.Icc 1 X from ⟨xp,le_rfl⟩) t.le
    have l := Real.log_le_log (by positivity : (0:ℝ)<k) (Nat.cast_le.mpr (Nat.le_succ k))
    have z := Convex.norm_image_sub_le_of_norm_deriv_le (fun r _ => ψ.differentiable r)
      (fun r _ => (h r).2) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ (y k)) (Set.mem_univ (y (k+1)))
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold y; linarith : 0 ≤ y (k+1)-y k)] at z
    rw [show f (k+1)-f k = ψ (y (k+1))*((w (k+1):ℂ)-w k) +
      (ψ (y (k+1))-ψ (y k))*w k by unfold f; rw [b _ p,b _ (by omega : 0 < k+1)]; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u),abs_of_nonneg pos]
    apply (add_le_add (mul_le_mul_of_nonneg_right (h _).1 (sub_nonneg.mpr u))
      (mul_le_mul z s pos ((norm_nonneg _).trans z))).trans
    unfold v y
    exact le_of_eq (by ring)
  have first : ‖f 1‖ ≤ C*w 1 := by
    have p := nn 1 (mem_Icc.mpr ⟨le_rfl,xp⟩)
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_right (h _).1 p
  apply (char_abel ne f v xp d).trans
  apply (mul_le_mul_of_nonneg_right (sub_le_sub (add_le_add first (le_refl (v X))) (le_refl (v 1))) (by positivity : (0:ℝ)≤2*q)).trans
  unfold v
  rw [Nat.cast_one,Real.log_one]
  exact le_of_eq (by ring)
end
end LargeGaps
