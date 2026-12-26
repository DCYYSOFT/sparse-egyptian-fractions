import LargeGaps.ThetaCap
namespace LargeGaps
open Filter Finset
open scoped Topology

def WindowDistribution : Prop :=
  ∀ (a b ρ : ℝ) (v M : ℕ), 0 < a → a < b → 0 < ρ → ρ < 1/4 → 0 < M →
    ∃ E : ℕ → ℕ → ℝ, (∀ N q, 0 ≤ E N q) ∧
      (∀ᶠ N in atTop, ∀ q : ℕ, 0 < q → ∀ x : ℕ, x.Coprime (M*q) →
        |thetaWindow a b v N (M*q) x - (b-a)*N/(M*q).totient| ≤ E N q) ∧
      ∀ d : ℕ, ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ N : ℕ in atTop,
        ∑ q ∈ Icc 1 ⌊(N:ℝ)^ρ⌋₊, E N q ≤ V*N/(1+Real.log N)^d

namespace Design
variable {h : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ)

theorem prime_passage (dist : WindowDistribution) (i : Fin h)
    (hu : 0 < u) (hu' : u < 1) (cut : spacing δ h * 2^scaleCount h ≤ u) :
    Tendsto (D.primeMean i) atTop (𝓝 (betaWeight δ h)) := by
  have p := L.pos i
  have dp := D.pos
  obtain ⟨E,nn,est,bv⟩ := dist (L.A i*a) (L.A i*b) (2*δ) (L.B i)
    (L.A i*modulus D.w) (mul_pos (by positivity) D.left)
    (mul_lt_mul_of_pos_left D.room (by positivity)) (by positivity) (by linarith [D.upper])
    (Nat.mul_pos p (modulus_pos _))
  obtain ⟨K,hk,hcap⟩ := D.theta_cap i
  let F := fun N q => if q ≤ N then min (E N q) (capError K N q) else E N q
  have fpos : ∀ᶠ N : ℕ in atTop, ∀ q, 0 ≤ F N q := by
    filter_upwards [eventually_gt_atTop 1] with N hn q
    have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    unfold F
    split
    · exact le_min (nn N q) (by unfold capError; positivity)
    · exact nn N q
  apply D.prime_of_error i hu hu' cut
  apply D.prime_error i F
  · filter_upwards [est,hcap,fpos] with N hb hc hp
    refine ⟨hp,?_⟩
    intro q hq co x hx
    have z := D.theta_transfer i N (E N) hb q hq co x hx
    unfold F
    split
    · exact le_min z (hc q hq (by assumption) x)
    · exact z
  apply weighted_limit dp D.upper F hk
  · filter_upwards [fpos,eventually_ge_atTop 1] with N hp hn q hq
    have n : (1:ℝ) ≤ N := by exact_mod_cast hn
    have hi : q ≤ N := (mem_Icc.mp hq).2.trans (Nat.floor_le_of_le
      (by simpa using Real.rpow_le_rpow_of_exponent_le n (show 2*δ ≤ 1 by linarith [D.upper])))
    exact ⟨hp q,by rw [show F N q = min (E N q) (capError K N q) from ite_eq_left hi]; exact min_le_right ..⟩
  intro d
  obtain ⟨V,hv,v⟩ := bv d
  refine ⟨V,hv,?_⟩
  filter_upwards [v] with N hn
  refine le_trans (sum_le_sum ?_) hn
  intro q _
  unfold F
  split
  · exact min_le_left .. 
  · exact le_rfl
end Design
end LargeGaps
