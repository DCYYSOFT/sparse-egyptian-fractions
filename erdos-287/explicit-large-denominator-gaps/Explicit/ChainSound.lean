import Explicit.ChainCert
namespace Explicit.Lattice.Rays.Cert
open Real Mark Filter Topology
noncomputable section
def passes (i k : Entry) (s : List ℤ) : Bool :=
  let R := chain i k (right i) s (left i)
  R.ok && decide (|10^9*R.J-6*10^8*den4 i k*entryInt i k|+10^9*R.E ≤ 6*10^10*den4 i k)

theorem certify_limit {i k : Entry} {R : Result} {y : ℝ}
    (e : |6*10^18*y-R.J| ≤ (R.E:ℝ))
    (h : |10^9*R.J-6*10^8*den4 i k*entryInt i k|+10^9*R.E ≤ 6*10^10*den4 i k) :
    |factor i k*y-entry i k| ≤ 1/10^8 := by
  have t : |10^9*(R.J:ℝ)-6*10^8*den4 i k*entryInt i k|+10^9*R.E ≤ 6*10^10*(den4 i k:ℝ) := by
    exact_mod_cast h
  have p : (0:ℝ) < den4 i k := by exact_mod_cast den_pos i k
  rw [factor,unitScale,entry,abs_le]
  constructor <;> field_simp <;> linarith only [abs_le.mp e,t,
    (le_abs_self (10^9*(R.J:ℝ)-6*10^8*den4 i k*entryInt i k)),
    (neg_le_abs (10^9*(R.J:ℝ)-6*10^8*den4 i k*entryInt i k))]

theorem passes_sound {i k : Entry} (a : 5 ≤ i.val) {s : List ℤ} (v : passes i k s = true) :
    ∀ᶠ m in atTop, |mixedSum i k m-entry i k| ≤ 1/10^7 := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨y,h,e⟩ := chain_claim _ _ _ _ _ v.1
  have g := certify_limit e v.2
  filter_upwards [(Metric.tendsto_nhds.mp h) (1/10^8) (by norm_num)] with m t
  rw [Real.dist_eq,segment_full a] at t
  exact (abs_sub_le _ _ _).trans ((add_le_add t.le g).trans (by norm_num))
end
end Explicit.Lattice.Rays.Cert
