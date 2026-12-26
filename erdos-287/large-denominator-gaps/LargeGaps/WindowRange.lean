import LargeGaps.LogTest
namespace LargeGaps
open Finset ArithmeticFunction
open scoped SchwartzMap
noncomputable section

structure WindowRange (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) : Prop where
  pos : 0 < N
  le : N ≤ X
  closed : closedWindow ψ N X
  low : ∀ n : ℕ, n^2 ≤ X → 0 < n → kernelAt ψ N n = 0

variable {ψ : 𝓢(ℝ,ℂ)} {N X s : ℕ} {I : Finset PrimitiveChar}

theorem WindowRange.logTest (h : WindowRange ψ N X) : WindowRange (logTest ψ) N X := by
  refine ⟨h.pos,h.le,fun n hn => ?_,fun n hn p => ?_⟩
  · rw [kernelAt,logTest_apply,show ψ _ = 0 from h.closed n hn,mul_zero]
  · rw [kernelAt,logTest_apply,show ψ _ = 0 from h.low n hn p,mul_zero]

theorem WindowRange.lower (h : WindowRange ψ N X) {D : ℕ} (d : D^2 ≤ X) :
    lowWindow ψ N D := fun n hn p => h.low n ((Nat.pow_le_pow_left hn 2).trans d) p

theorem vaughan_range (ψ : 𝓢(ℝ,ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {N X s : ℕ} {I : Finset PrimitiveChar}, WindowRange ψ N X →
      0 < s → (s^16)^100 ≤ X → logSize X ≤ (s:ℝ)^4 →
      (∀ x ∈ I, x.q ≤ s^16) → (∀ x ∈ I, x.χ ≠ 1) →
      meanProbe ψ N X I vonMangoldt ≤ A*(X*(s:ℝ)^15) := by
  obtain ⟨C,c,w⟩ := lambda_control
  obtain ⟨K,k,t⟩ := type_one ψ
  have cp := zero_le_one.trans c
  have nn := waveCost_nn ψ
  refine ⟨2*K+waveCost ψ*2*C,by positivity,?_⟩
  intro N X s I h p r le q ne
  have rp : 0 < s^16 := by positivity
  have d : ((s^16)^18)^2 ≤ X := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right rp (by decide : 18*2 ≤ 100)).trans r
  exact (vaughan_mean h.closed (h.lower d) (by positivity) (by rw [← sq]; exact d)
    (Nat.pow_le_pow_right rp (by decide)) q ne cp (w I _ rp q _ _ le_rfl) k t).trans
    (large_cost ψ cp k.le p r le)
end
end LargeGaps
