import LargeGaps.BandSquare
namespace LargeGaps.Design
open Finset Filter Lines
open scoped Classical
noncomputable section
variable {h R : ℕ} {L : Lines (Fin h)} {a b δ l u v r : ℝ} (D : Design L a b δ)

theorem outer_sharp (i : Fin h) (F : LogBand l u v r) (br : b ≤ R)
    (left : u < L.A i*a) (right : L.A i*b < v) :
    ∀ᶠ N : ℕ in atTop, D.primeLog i N * Real.log (L.A i*a*N) ≤ D.smoothLineSum i F.ψ N R := by
  have ap := D.left
  have bp := ap.trans D.room
  have ai := L.pos i
  filter_upwards [offset_small i right,eventually_gt_atTop 0] with N z np
  rw [D.smooth_sum,D.prime_sharp,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun n => (L.eval n i).Prime) (window_inside ap bp br N)) ?_)
  · apply sum_le_sum
    intro n m
    obtain ⟨x,y⟩ := (mem_window ap.le bp.le).mp (mem_filter.mp m).1
    have p := (mem_filter.mp m).2
    have low : L.A i*a*N < (L.eval n i:ℝ) := by
      unfold eval
      push_cast
      nlinarith [mul_lt_mul_of_pos_left x (by positivity : (0:ℝ) < L.A i)]
    have hi : (L.eval n i:ℝ) ≤ v*N := by
      unfold eval
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) (L.A i))]
    rw [F.one np p.pos ((mul_lt_mul_of_pos_right left (by positivity : (0:ℝ) < N)).trans low) hi,one_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) low.le) (D.weight_nn i N n p)
  · intro n m _
    have p := (mem_filter.mp m).2
    exact mul_nonneg (D.weight_nn i N n p) (mul_nonneg (F.nn _ _)
      (Real.log_nonneg (by exact_mod_cast p.pos)))

theorem inner_sharp (i : Fin h) (F : LogBand l u v r) (br : b ≤ R)
    (left : L.A i*a < l) (right : r < L.A i*b) :
    ∀ᶠ N : ℕ in atTop, D.smoothLineSum i F.ψ N R ≤ D.primeLog i N * Real.log (L.A i*b*N) := by
  have ap := D.left
  have bp := ap.trans D.room
  have ai := L.pos i
  filter_upwards [offset_small i left,eventually_gt_atTop 0] with N z np
  rw [D.smooth_sum,D.prime_sharp,sum_mul]
  have t (n : ℕ) (p : (L.eval n i).Prime) (nz : kernelAt F.ψ N (L.eval n i) ≠ 0) :
      n ∈ window a b N ∧ (L.eval n i:ℝ) ≤ L.A i*b*N := by
    obtain ⟨x,y⟩ := F.supp np p.pos nz
    have hi := y.trans (mul_le_mul_of_nonneg_right right.le (Nat.cast_nonneg N))
    refine ⟨(mem_window ap.le bp.le).mpr ⟨?_,?_⟩,hi⟩
    · apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) (L.A i))
      unfold eval at x
      push_cast at x
      linarith
    · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < L.A i)
      unfold eval at hi
      push_cast at hi
      linarith [Nat.cast_nonneg (α := ℝ) (L.B i)]
  have e := sum_subset (f := fun n => D.lineWeight i N n *
      ((kernelAt F.ψ N (L.eval n i)).re * Real.log (L.eval n i)))
      (filter_subset_filter (fun n => (L.eval n i).Prime) (window_inside ap bp br N))
  rw [← e (by
    intro n m j
    have p := (mem_filter.mp m).2
    have z' : kernelAt F.ψ N (L.eval n i) = 0 := by
      by_contra nz
      exact j (mem_filter.mpr ⟨(t n p nz).1,p⟩)
    simp [z'])]
  apply sum_le_sum
  intro n m
  have p := (mem_filter.mp m).2
  apply mul_le_mul_of_nonneg_left _ (D.weight_nn i N n p)
  have q : (1:ℝ) ≤ L.eval n i := by exact_mod_cast p.pos
  by_cases k : kernelAt F.ψ N (L.eval n i) = 0
  · rw [k,Complex.zero_re,zero_mul]
    apply Real.log_nonneg
    have y := (mem_Ioc.mp (mem_filter.mp m).1).1
    have le : (n:ℝ) ≤ b*N := ((mem_window ap.le bp.le).mp (mem_filter.mp m).1).2
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast ai)
      ((show (1:ℝ) ≤ n by exact_mod_cast (Nat.zero_le _).trans_lt y).trans le)
  exact (mul_le_of_le_one_left (Real.log_nonneg q) (F.upper _ _)).trans
    (Real.log_le_log (by exact_mod_cast p.pos) (t n p k).2)
end
end LargeGaps.Design
