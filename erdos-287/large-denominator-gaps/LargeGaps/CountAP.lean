import LargeGaps.Signs
import LargeGaps.UnitClass
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def apSum (f : 𝓢(ℝ, ℂ)) (A R d : ℕ) (B n₀ : ℤ) (N : ℕ) :=
  ∑' n : ℤ, if (R:ℤ) ∣ n-n₀ ∧ (d:ℤ) ∣ A*n+B then f (n/(N:ℝ)) else 0

theorem count_ap (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A R d q : ℕ) [NeZero q], q = A*R → 0 < d →
    ∀ (B n₀ : ℤ) (N : ℕ), 0 < N → R*d ≤ N^2 →
    |(-2*Real.pi)*(B/((A:ℝ)*N))| ≤ 1 →
    ∀ c : ZMod q, c = A*n₀+B → IsUnit c →
    let w : ℝ := N/((R:ℝ)*d)
    let b : ℝ := B/((A:ℝ)*N)
    let j := (d:ZMod q)⁻¹*c
    ‖apSum f A R d B n₀ N -
      (if d.Coprime q then (w:ℂ)*(∫ x : ℝ, f x) +
        (∑ l ∈ Icc 1 (N^4), term f b w j (1*(l:ℤ))) +
        (∑ l ∈ Icc 1 (N^4), term f b w j (-1*(l:ℤ))) else 0)‖ ≤ C/(N:ℝ)^29 := by
  obtain ⟨C,hc,h⟩ := short_period f
  refine ⟨C,hc,?_⟩
  intro A R d q nq eq dp B n₀ N np size hb c ec unit w b j
  subst q
  by_cases hd : d.Coprime (A*R)
  · rw [ite_eq_left hd,← zero_term f b w j,← signs (N^4) (term f b w j)]
    apply h A R d dp B n₀ N (by positivity) (by exact_mod_cast size) hb
      (ZMod.unitOfCoprime d hd) (ZMod.coe_unitOfCoprime ..) j _ _ (outside_cut N)
    unfold j
    rw [ec]; rfl
  · rw [ite_eq_right hd,sub_zero]
    rw [ec] at unit
    have zero : apSum f A R d B n₀ N = 0 := by
      unfold apSum
      refine Eq.trans ?_ (show (∑' _ : ℤ, (0:ℂ)) = 0 by simp)
      apply tsum_congr
      intro n
      exact ite_eq_right (fun v => hd (unit_class unit v.1 v.2))
    rw [zero,norm_zero]
    positivity
end
end LargeGaps
