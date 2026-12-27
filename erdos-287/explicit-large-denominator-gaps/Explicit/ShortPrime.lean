import Explicit.Decreasing
namespace Explicit.Products
open Real Distribution SieveBound LargeGaps Finset Perron
noncomputable section
variable {H M p : ℕ} {x : PrimitiveChar} {l u : ℝ}

theorem prime_strip (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (c : p.Coprime x.q) (e : x.χ ≠ 1) (v : (x.q:ℝ) ≤ exp (Z (scale M)))
    (t : 0 < l) (a : log (scale M)/10^70 ≤ log l) (b : log u ≤ 2*log (scale M))
    (s : l ≤ u) :
    ‖primeInterval x l u‖ ≤ 2*u*exp (-Y (scale M)/3) := by
  let _ : NeZero x.q := ⟨x.pos.ne'⟩
  have r : x.q ≠ 1 := fun w => e (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
    ((show x.χ.conductor = x.q from x.prim).trans w))
  have g (T : ℝ) (i : l ≤ T) (j : T ≤ u) :
      ‖primeSum x.χ T‖ ≤ u*exp (-Y (scale M)/3) := by
    have k := t.trans_le i
    have y := theta_uniform h m d x c (v.trans (exp_le_exp.mpr (by linarith [Z_lower h m]))) k
      (scope_of_range h m (by linarith [log_le_log t i,Design.log_ten h m])
        ((log_le_log k j).trans b))
    rw [ite_eq_right r,sub_zero] at y
    exact y.trans (mul_le_mul_of_nonneg_right j (exp_pos _).le)
  rw [primeInterval,two_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (g u s le_rfl) (g l le_rfl s))

theorem strip_count (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (c : p.Coprime x.q) (e : x.χ ≠ 1) (v : (x.q:ℝ) ≤ exp (Z (scale M)))
    (t : 0 < l) (a : log (scale M)/10^70 ≤ log l) (b : log u ≤ 2*log (scale M))
    (s : l ≤ u) :
    ‖∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊ with n.Prime, x.val n‖ ≤ 2*u*exp (-Y (scale M)/3) := by
  have p' := t.trans_le s
  by_cases j : ⌊l⌋₊ < ⌊u⌋₊
  · let f := fun n : ℕ => (log n)⁻¹
    let z := fun n => logWeight n * x.val n
    have w : 1 ≤ log l := by linarith [room h m,level_room h m]
    have y (n : ℕ) (g : ⌊l⌋₊ < n) : 1 ≤ log n :=
      w.trans (log_le_log t ((Nat.floor_lt t.le).mp g).le)
    have k : (∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊ with n.Prime, x.val n) =
        ∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, (f n:ℂ)*z n := by
      rw [sum_filter]
      refine sum_congr rfl fun n i => ?_
      have nn : log n ≠ 0 := by linarith [y n (mem_Ioc.mp i).1]
      by_cases g : n.Prime
      · simp only [f,z,logWeight,Design.thetaWeight,ite_eq_left g,Complex.ofReal_inv]
        exact (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr nn) _).symm
      · simp [z,logWeight,Design.thetaWeight,g]
    rw [k]
    have g : f (⌊l⌋₊+1) ≤ 1 := inv_le_one_of_one_le₀ (y _ (Nat.lt_succ_self _))
    refine (decreasing j f z (fun n _ => inv_nonneg.mpr (log_natCast_nonneg _)) ?_ ?_).trans
      (mul_le_of_le_one_left (by positivity) g)
    · intro n i
      have q : ⌊l⌋₊ < n := (mem_Ico.mp i).1
      unfold f
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by linarith [y n q])
        (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt q)) (Nat.cast_le.mpr (Nat.le_succ n)))
    · intro n i
      obtain ⟨q,r⟩ := mem_Ioc.mp i
      have m' := (Nat.floor_lt t.le).mp q
      have v' := (Nat.le_floor_iff p'.le).mp r
      have o := prime_strip h m d c e v t a ((log_le_log (t.trans m') v').trans b) m'.le
      rw [prime_block _ m'.le,Nat.floor_natCast] at o
      exact o.trans (by gcongr)
  rw [Ioc_eq_empty j,filter_empty,sum_empty,norm_zero]
  positivity
end
end Explicit.Products
