import Explicit.FactorLimit
namespace Explicit.Design
open LargeGaps Finset Filter
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {k H p : ℕ} (D : Design k H p) (x y : ι → ℂ)
variable {t w : ℝ}

theorem outside_bound (prime : Bool) (m : Fintype.card ι + prime.toNat = H) (a : 0 < t)
    (v : 0 ≤ w) (l : 1920*(H:ℝ)^2*w ≤ 1/2)
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) (z : ∀ i, t*‖x i‖ ≤ w) :
    ‖D.outside x y (selector prime) t / (Local.constant H D.forbidden:ℂ)-1‖ ≤ 3840*(H:ℝ)^2*w := by
  have d : Fintype.card ι ≤ H := by omega
  have u : (Local.constant H D.forbidden:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have c : Tendsto (fun B => ((∏ q ∈ D.poolAt B, LargeGaps.density H 0 q : ℝ):ℂ)) atTop
      (𝓝 (Local.constant H D.forbidden:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp D.zero_limit
  have r := (D.factor_limit_pool x y d (selector_le prime) a hx hy).div c u
  apply le_of_tendsto (r.sub_const 1).norm
  filter_upwards [c.eventually (isOpen_ne.eventually_mem u)] with B h
  have h' : (∏ q ∈ D.poolAt B, (LargeGaps.density H 0 q:ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_prod]
    exact h
  have g (q : Above (H^2)) := Local.prime_split univ x y q D.large prime
    (by rwa [card_univ]) a.le (fun i _ => zero_le_one.trans (hx i)) (fun i _ => zero_le_one.trans (hy i))
  change ‖(∏ q ∈ D.poolAt B, factor univ (selector prime) (phases x t) (phases y t) q) /
    ((∏ q ∈ D.poolAt B, LargeGaps.density H 0 q : ℝ):ℂ)-1‖ ≤ _
  simp_rw [g]
  rw [prod_mul_distrib,Complex.ofReal_prod,mul_div_cancel_left₀ _ h']
  exact Local.finite_ratio univ x y D.large (by rwa [card_univ]) a.le v l
    (fun i _ => zero_le_one.trans (hx i)) (fun i _ => zero_le_one.trans (hy i)) (fun i _ => z i) _
end
end Explicit.Design
