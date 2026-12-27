import Explicit.TallySum
namespace Explicit.Lattice
open Finset
noncomputable section

theorem order_vanish {d r : ℕ} (e : r < d) (f : (Fin d → ℕ) → ℝ) : ordered d r f = 0 := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    rw [ordered]
    refine sum_eq_zero fun i t => ?_
    have q := mem_Ioc.mp t
    rw [ih (by omega : r-i < d),zero_div]

theorem expect_extend {r k : ℕ} (h : r < k) (f : Stat) :
    expect r f = ∑ d ∈ range k, ordered d r (f d)/d.factorial := by
  refine sum_subset (range_mono h) fun d _ i => ?_
  rw [mem_range] at i
  rw [order_vanish (by omega : r < d),zero_div]

theorem insertion (u : SeqR) {f : Stat} (h : symmetric f) (r : ℕ) :
    expect r (fun d y => tally u d y*f d y) =
      ∑ i ∈ Ioc 0 r, u i*expect (r-i) (prepend i f)/i := by
  have e (d : ℕ) :
      ordered (d+1) r (fun y => tally u (d+1) y*f (d+1) y)/(d+1).factorial =
      ∑ i ∈ Ioc 0 r, u i*(ordered d (r-i) (prepend i f d)/d.factorial)/i := by
    rw [tally_step u r (h _),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,
      mul_div_mul_left _ _ (by positivity),sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [div_right_comm, mul_div_assoc]
    rfl
  have z : ordered 0 r (fun y => tally u 0 y*f 0 y) = 0 := by simp [ordered,tally]
  rw [expect,sum_range_succ',z,zero_div,add_zero]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i t => ?_
  have y := mem_Ioc.mp t
  rw [← sum_div,← mul_sum,expect_extend (by omega : r-i < r)]

theorem pair_insert (u v w : SeqR) (r : ℕ) :
    expect r (fun d y => tally u d y*(delta v d y*delta w d y)) =
      ∑ i ∈ Ioc 0 r, u i*pair (r-i) (stepDiff i v) (stepDiff i w)/i := by
  have h : symmetric (fun d y => delta v d y*delta w d y) :=
    fun d x y t => congrArg₂ (· * ·) (symm_delta v d x y t) (symm_delta w d x y t)
  rw [insertion u h]
  have e (i : ℕ) : prepend i (fun d y => delta v d y*delta w d y) =
      fun d y => delta (stepDiff i v) d y*delta (stepDiff i w) d y := by
    funext d y
    simp only [prepend,delta_cons]
  simp only [e,pair]
end
end Explicit.Lattice
