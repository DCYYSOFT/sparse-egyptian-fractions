import LargeGaps.Design
import LargeGaps.RoughDivisor
namespace LargeGaps
open Filter Finset Lines
open scoped Classical Topology
noncomputable section

def score (N : ℕ) (u : ℝ) (v : SmoothLine) (x : ℕ) : ℝ :=
  if Rough N u x then sieveValue N x v.f ^ 2 else 0

theorem score_nonneg (N : ℕ) (u : ℝ) (v : SmoothLine) (x : ℕ) : 0 ≤ score N u v x := by
  unfold score
  split <;> positivity

variable {g m N x : ℕ} {u r : ℝ}

theorem score_bound (v : ShortWeight m g r) (np : 1 < N) (up : 0 < u) (xp : 0 < x)
    (small : x ≤ N^2) : score N u v.v x ≤ 4^((2:ℝ)/u) := by
  unfold score
  split
  · rename_i h
    exact rough_bound np up xp small h v.v.f (fun t ht =>
      (abs_of_nonneg (v.range t ht).1).trans_le (v.range t ht).2)
  · positivity

theorem score_prime (v : ShortWeight m g r) (np : 1 < N) (prime : x.Prime)
    (large : (N:ℝ)^u < x) (extra : (N:ℝ)^r < x) : score N u v.v x = 1 := by
  rw [score,ite_eq_left (prime_rough prime large),sieve_one np prime.pos
    (prime_rough prime extra) _ v.start (fun t ht => v.cut t ht.le),one_pow]

theorem power_small {a : ℝ} (ha : 0 < a) (hu : u < 1) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^u < a*N := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hu)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (gt_mem_nhds ha),eventually_gt_atTop 0] with n hn np
  change (n:ℝ)^(-(1-u)) < a at hn
  rw [neg_sub,Real.rpow_sub (by positivity),Real.rpow_one,div_lt_iff₀ (by positivity)] at hn
  exact hn

namespace Design
variable {h : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

theorem values_large (hu : u < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ D.points N, ∀ i, (N:ℝ)^u < L.eval n i := by
  filter_upwards [power_small D.left hu] with N hn n he i
  have e := (mem_window D.left.le (D.left.trans D.room).le).mp (mem_filter.mp he).1
  exact (hn.trans e.1).trans_le (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left n (L.pos i)).trans (Nat.le_add_right ..)))

theorem majorize (v : ShortWeight m g r) (hu : u < 1) (hr : r < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ D.points N, ∀ i,
      (if (L.eval n i).Prime then (1:ℝ) else 0) ≤ score N u v.v (L.eval n i) := by
  filter_upwards [D.values_large hu,D.values_large hr,eventually_gt_atTop 1] with N h1 h2 np n hn i
  split
  · rename_i p
    exact (score_prime v np p (h1 n hn i) (h2 n hn i)).ge
  · exact score_nonneg _ _ _ _
end Design
end
end LargeGaps
