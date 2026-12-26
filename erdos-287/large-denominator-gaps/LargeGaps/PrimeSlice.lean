import LargeGaps.LocalMeans
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ)

def primeSum (i : Fin h) (N : ℕ) :=
  ∑ n ∈ D.points N with (L.eval n i).Prime, D.sliceSum (single i) N n ^ 2

def primeLog (i : Fin h) (N : ℕ) :=
  ∑ n ∈ D.points N with (L.eval n i).Prime,
    D.sliceSum (single i) N n ^ 2 * Real.log (L.eval n i)

theorem prime_pin (i : Fin h) (hu : 0 < u) (hu' : u < 1)
    (cut : spacing δ h * 2^scaleCount h ≤ u) :
    ∀ᶠ N in atTop, D.primeMean i N = D.primeSum i N / D.total N := by
  filter_upwards [D.values_large hu',eventually_gt_atTop 1] with N hN hn
  rw [primeMean,mean,primeSum,sum_div,sum_filter]
  apply sum_congr rfl
  intro n hm
  have p := (mem_window D.left.le (D.left.trans D.room).le).mp (mem_filter.mp hm).1
  have np : 0 < n := by exact_mod_cast lt_trans (by have := D.left; positivity : 0 < a*N) p.1
  split
  · rename_i pr
    rw [mul_one,prob,D.pin (single i) hn np hu cut]
    intro j
    have e : j = 0 := Subsingleton.elim .. 
    rw [e,onSet,single_eq]
    exact prime_rough pr (hN n hm i)
  · rw [mul_zero]

theorem log_sandwich (i : Fin h) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      D.primeSum i N * Real.log (a*N) ≤ D.primeLog i N ∧
      D.primeLog i N ≤ D.primeSum i N * Real.log (B*N) := by
  let B := (L.A i:ℝ)*b + L.B i
  have ap := D.left
  have bp := D.left.trans D.room
  have ai := L.pos i
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  have en : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [primeSum,primeLog,sum_mul,sum_mul]
  constructor <;> apply sum_le_sum <;> intro n m <;>
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  · have p := (mem_window ap.le bp.le).mp (mem_filter.mp (mem_filter.mp m).1).1
    exact Real.log_le_log (by positivity) (p.1.le.trans (Nat.cast_le.mpr
      ((Nat.le_mul_of_pos_left n ai).trans (Nat.le_add_right ..))))
  · have p := (mem_window ap.le bp.le).mp (mem_filter.mp (mem_filter.mp m).1).1
    apply Real.log_le_log (by exact_mod_cast (mem_filter.mp m).2.pos)
    unfold B eval
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left p.2 (Nat.cast_nonneg (L.A i)),
      mul_le_mul_of_nonneg_left en (Nat.cast_nonneg (L.B i))]
end
end LargeGaps.Design
