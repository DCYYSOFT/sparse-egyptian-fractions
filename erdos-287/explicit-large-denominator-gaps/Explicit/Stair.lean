import Explicit.MeshReduction
namespace Explicit.Lattice
open Real MeasureTheory Filter Topology Finset
noncomputable section
variable {m : ℕ}
def tick (m : ℕ) (x : ℝ) := ⌈x*m⌉₊
def stair (m : ℕ) (x : ℝ) := (tick m x:ℝ)/m

theorem tile (h : 0 < m) (k : ℕ) (x : ℝ)
    (i : x ∈ Set.Ioc ((k:ℝ)/m) (((k+1:ℕ):ℝ)/m)) : tick m x = k+1 := by
  have p : (0:ℝ) < m := Nat.cast_pos.mpr h
  have b : k < tick m x := Nat.lt_ceil.mpr ((div_lt_iff₀ p).mp i.1)
  have c : tick m x ≤ k+1 := Nat.ceil_le.mpr ((le_div_iff₀ p).mp i.2)
  omega

theorem staircase (h : 0 < m) (f : ℕ → ℝ) (k : ℕ) :
    IntervalIntegrable (fun x => f (tick m x)) MeasureTheory.volume 0 (k/m) ∧
    (∫ x in (0:ℝ)..(k/m), f (tick m x)) = ∑ i ∈ Ioc 0 k, f i/m := by
  have p : (0:ℝ) < m := Nat.cast_pos.mpr h
  induction k with
  | zero => simp
  | succ k ih =>
    let a := (k:ℝ)/m
    let b := ((k+1:ℕ):ℝ)/m
    have e : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) p.le
    have j : Set.EqOn (fun _ => f (k+1)) (fun x => f (tick m x)) (Set.Ioc a b) :=
      fun x i => congrArg f (tile h k x i).symm
    have u : IntervalIntegrable (fun x => f (tick m x)) MeasureTheory.volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le e).mpr
        ((integrableOn_const measure_Ioc_lt_top.ne).congr_fun j measurableSet_Ioc)
    refine ⟨ih.1.trans u,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 u,ih.2,
      sum_Ioc_succ_top (Nat.zero_le k),intervalIntegral.integral_of_le e,
      ← setIntegral_congr_fun measurableSet_Ioc j,setIntegral_const,
      volume_real_Ioc,max_eq_left (sub_nonneg.mpr e),smul_eq_mul]
    unfold a b
    rw [Nat.cast_add_one]
    ring

theorem stair_two (h : 0 < m) (f : ℕ → ℝ) :
    IntegrableOn (fun x => f (tick m x)) (Set.Ioc 0 2) ∧
    (∫ x in Set.Ioc (0:ℝ) 2, f (tick m x)) = ∑ i ∈ Ioc 0 (2*m), f i/m := by
  have t := staircase h f (2*m)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr h : (0:ℝ)<m).ne',
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num)] at t
  exact t
end
end Explicit.Lattice
