import LargeGaps.ScoreLimit
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h g m : ℕ} {L : Lines (Fin h)} {a b δ r u : ℝ} (D : Design L a b δ)

def primeMean (i : Fin h) (N : ℕ) :=
  mean (D.points N) (D.prob N) (fun n => if (L.eval n i).Prime then (1:ℝ) else 0)

def jointMean (e : Order h 2) (v : SmoothLine) (N : ℕ) :=
  L.sumSquare D.w D.c a b (D.augment e v) N / D.total N

structure LocalMeans (v : SmoothLine) (u C : ℝ) : Prop where
  prime : ∀ i, Tendsto (D.primeMean i) atTop (𝓝 (betaWeight δ h))
  loss : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop,
    D.upperMean i v N - D.rawMean i u v N ≤ betaWeight δ h * C * u^2 + η
  joint : ∀ e, ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop,
    D.jointMean e v N ≤ twoK δ h / fullI δ h * lineEnergy v ^ 2 + η

include D in
theorem beta_pos : 0 < betaWeight δ h := div_pos D.shape_ok.jpos D.shape_ok.ipos

variable {C : ℝ} {v : ShortWeight m g r}

theorem prime_low (H : D.LocalMeans v.v u C) (i : Fin h) (η : ℝ) (he : 0 < η) :
    ∀ᶠ N in atTop, 1-η ≤ D.primeMean i N / betaWeight δ h := by
  have p := D.beta_pos
  filter_upwards [(H.prime i).eventually (lt_mem_nhds
    (show (1-η)*betaWeight δ h < betaWeight δ h by nlinarith))] with N hn
  exact (le_div_iff₀ p).mpr hn.le

theorem raw_low (H : D.LocalMeans v.v u C) (hr : 0 < r) (room : 2*(δ+r)<1)
    (i : Fin h) (η : ℝ) (he : 0 < η) :
    ∀ᶠ N in atTop, lineEnergy v.v-C*u^2-η ≤ D.rawMean i u v.v N / betaWeight δ h := by
  have p := D.beta_pos
  have z := half_pos (mul_pos p he)
  filter_upwards [(D.upper_limit i v hr room).eventually (lt_mem_nhds
    (sub_lt_self _ z)), H.loss i _ z] with N hn hl
  rw [le_div_iff₀ p]
  linarith

theorem pair_high (H : D.LocalMeans v.v u C) (hu : 0 < u)
    (cut : spacing δ h * 2^scaleCount h ≤ u) (i j : Fin h) (ne : i ≠ j)
    (η : ℝ) (he : 0 < η) :
    ∀ᶠ N in atTop, mean (D.points N) (D.prob N)
      (fun n => score N u v.v (L.eval n i) * score N u v.v (L.eval n j)) /
        betaWeight δ h ^ 2 ≤ lineEnergy v.v ^ 2 * correlation δ h + η := by
  have p := D.beta_pos
  have z := mul_pos he (pow_pos p 2)
  have eq : lineEnergy v.v ^ 2 * correlation δ h * betaWeight δ h ^ 2 =
      twoK δ h / fullI δ h * lineEnergy v.v ^ 2 := by
    have := D.shape_ok.ipos
    have := D.shape_ok.jpos
    unfold correlation betaWeight
    field_simp
  filter_upwards [D.expected_le (pair i j ne) v.v hu cut,H.joint (pair i j ne) _ z] with N hn hl
  simp only [term_two] at hn
  rw [div_le_iff₀ (by positivity),add_mul,eq]
  exact hn.trans hl
end
end LargeGaps.Design
