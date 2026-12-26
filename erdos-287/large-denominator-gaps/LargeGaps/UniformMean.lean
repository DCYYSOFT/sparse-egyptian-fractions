import LargeGaps.WindowRange
namespace LargeGaps
open Finset ArithmeticFunction Filter
open scoped SchwartzMap
noncomputable section

theorem uniform_mean (ψ : 𝓢(ℝ,ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ {N s : ℕ} {I : Finset PrimitiveChar},
      WindowRange ψ N X → 0 < s → (s^16)^100 ≤ X →
      (∀ x ∈ I, x.q ≤ s^16) → (∀ x ∈ I, x.χ ≠ 1) →
      meanProbe ψ N X I (logDerivAF vonMangoldt) ≤ A*(X*logSize X*(s:ℝ)^15) := by
  obtain ⟨C,c,w⟩ := lambda_control
  obtain ⟨K,k,t⟩ := type_one ψ
  obtain ⟨A,ap,a⟩ := vaughan_range ψ
  obtain ⟨B,bp,b⟩ := vaughan_range (logTest ψ)
  have cp := zero_le_one.trans c
  have nn := waveCost_nn ψ
  let E := (waveCost ψ*2+K)+(waveCost ψ*C*C+2*(waveCost ψ*16*C))
  have ep : 0 ≤ E := by unfold E; positivity
  refine ⟨max E (A+B),le_max_of_le_left ep,?_⟩
  filter_upwards [switch_upper] with X u N s I h p r q ne
  have xp := h.pos.trans_le h.le
  have l := logSize_one X
  have lp := zero_lt_one.trans_le l
  have rp : 0 < s^16 := by positivity
  have tp := switch_pos X
  rcases le_total ((s:ℝ)^4) (logSize X) with small|big
  · obtain ⟨d,e⟩ := joint_low rp r u.1
    have tx : switchAt X ≤ X := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans u.1
    have dx : (s^16)^18 ≤ X := (Nat.pow_le_pow_right rp (by decide : 18 ≤ 100)).trans r
    apply (selberg_mean h.closed (h.lower d) (h.lower e) (by positivity) dx tp tx q ne cp
      (w I _ rp q _ _ le_rfl) k t).trans
    exact (small_cost ψ cp k.le p xp small u.2).trans (mul_le_mul_of_nonneg_right
      (le_max_left E _) (by positivity))
  apply (log_probe ψ N X I).trans
  have z : |Real.log N| ≤ logSize X := by
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h.pos : (1:ℝ)≤N))]
    exact (le_add_of_nonneg_left zero_le_one).trans (logSize_mono h.pos h.le)
  apply (add_le_add (mul_le_mul_of_nonneg_left (a h p r big q ne) (abs_nonneg _))
    (b h.logTest p r big q ne)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right E (A+B))
    (by positivity : 0 ≤ (X:ℝ)*logSize X*s^15))
  rw [add_mul]
  apply add_le_add
  · convert mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ A*(X*(s:ℝ)^15)) using 1
    ring
  · convert mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ B*(X*(s:ℝ)^15)) using 1 <;> ring
end
end LargeGaps
