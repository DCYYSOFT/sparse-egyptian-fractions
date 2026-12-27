import Explicit.BandAverage
namespace Explicit.Lattice.Rays
open Real Finset Mark Filter Topology
noncomputable section
variable {i k : Entry} {m n j : ℕ}

def doubleValue (i k : Entry) :=
  ratio i*(diagonal i k*plainValue i k+ratio k*plainValue i k)

theorem double_point (v : 0 < j) (q : Fine m) (a : 5 ≤ i.val) (b : 5 ≤ k.val)
    (u : bandSum m i ≤ 2) (w : bandSum m k ≤ 2) :
    |mean i k j m-bandSum m i*(diagonal i k*plainValue i k+bandSum m k*plainValue i k)| ≤
      24/10^12 := by
  rw [double_select q a b]
  refine le_trans ?_ (show bandSum m i*(12/10^12) ≤ 24/10^12 by linarith)
  apply weighted_approx
  intro n t
  have h := single_approx v q (one_room q a t k)
  have e : |weighted m k (fun l => singleMass i k j m (m-n-l))-bandSum m k*plainValue i k| ≤
      8/10^12 := by
    refine (weighted_approx m k (B := 4/10^12) ?_).trans (by linarith)
    exact fun l p => single_approx v q (mark_room q a b t p)
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  unfold diagonal
  split <;> simp only [zero_mul,one_mul,abs_zero] <;> linarith only [h,e]

theorem double_main (v : 0 < j) (a : 5 ≤ i.val) (b : 5 ≤ k.val) :
    ∀ᶠ m in atTop, |mean i k j m-doubleValue i k| ≤ 3/10^11 := by
  have h : Tendsto (fun m => bandSum m i*(diagonal i k*plainValue i k+bandSum m k*plainValue i k))
      atTop (𝓝 (doubleValue i k)) :=
    (band_limit a).mul (tendsto_const_nhds.add ((band_limit b).mul_const _))
  filter_upwards [fine_eventually,band_bound a,band_bound b,
    (Metric.tendsto_nhds.mp h) (1/10^12) (by norm_num)] with m q u w t
  rw [Real.dist_eq] at t
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (double_point v q a b u w) t.le).trans (by norm_num))
end
end Explicit.Lattice.Rays
