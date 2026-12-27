import Explicit.DefectSum
namespace Explicit.Products
set_option maxRecDepth 8192
open Real Distribution LargeGaps Finset
noncomputable section
variable {H M F q p r : ℕ} {l u : ℝ} {ws : List Window}

theorem induced_numeric (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u) :
    2*(⌊u⌋₊:ℝ)*exp (Z (scale M)/10000)/exp (10*Z (scale M)) ≤
      scale M*exp (-Z (scale M)) := by
  have a := (Nat.floor_le (s.scope h m s.ord le_rfl).1.le).trans (s.hi.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (power_saving h m)) (Nat.cast_nonneg _)))
  have t : 2 ≤ exp (Z (scale M)/100) := by linarith [tiny_const h m]
  rw [div_le_iff₀ (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul t a (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_assoc,mul_assoc (scale M:ℝ)]
  simp only [← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Z_lower h m])) (by positivity)

theorem product_defect (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (g : ∀ w ∈ ws, valid (scale M) w) (len : ws.length ≤ 2*10^70)
    (v : F*q ∈ Icc 1 (maxLevel (scale M))) (c : p.Coprime (F*q))
    (a : r.Coprime (F*q)) (b : (F:ℝ) ≤ exp (log (scale M)/10^70))
    (sf : Squarefree q) (k : F.Coprime q) :
    ∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, |coeff ws n| * ‖defect (scale M) p r (F*q) n‖ ≤
      scale M * exp (-Z (scale M)) * (4^q.primeFactors.card/q) := by
  obtain ⟨i,j⟩ := mem_Icc.mp v
  have t := Design.log_ten h m
  have y := span_mod h m s j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (induced_numeric h m s) (by positivity))
  apply Context.total
  refine ⟨i,j,c,a,sf,k,Nat.floor_mono s.ord,Nat.le_floor (y.trans s.ord),
    (exp_pos _).le,exp_pos _,?_,?_⟩
  · intro n _
    rw [abs_of_nonneg (coeff_nn _ _)]
    exact (coeff_bound _ _).trans (factorial_cost h m len)
  · intro n x e
    have f := product_rough ws g (by linarith) e
    have np := Nat.zero_lt_of_lt (mem_Ioc.mp x).1
    refine ⟨rough_base h m f np b (Nat.pos_of_mul_pos_right i),fun o => ?_⟩
    have w := rough_dvd (by linarith) f np (Nat.gcd_dvd_left n q) o
    exact (exp_le_exp.mpr (cutoff_floor h m)).trans w.le
end
end Explicit.Products
