import Explicit.PathPeriod
import Explicit.LongProduct
namespace Explicit.Design
open Geometry LargeGaps Real Finset
open Explicit.Oscillation
open scoped Classical SchwartzMap
noncomputable section

structure FourWeights (N : ℕ) where
  u : ℕ → ℂ
  v : ℕ → ℂ
  s : ℕ → ℂ
  t : ℕ → ℂ
  un : ∀ x ∈ Icc 1 (longTop N), ‖u x‖ ≤ 1
  vn : ∀ x ∈ Icc 1 (longTop N), ‖v x‖ ≤ 1
  sn : ∀ x ∈ Icc 1 (longTop N), ‖s x‖ ≤ 1
  tn : ∀ x ∈ Icc 1 (longTop N), ‖t x‖ ≤ 1

variable {k H p q B N M : ℕ} (D : Design k H p) (e : Order k H 2) (i j : Fin 2)
variable (f : D.PathIndex B q)

def pathEval (w : FourWeights N) (n : ℕ) :=
  expand_four (longTop N) (D.routesLong e i f (longTop N)) w.u w.v w.s w.t (D.pathFlag e i j f n)

abbrev LongConfig (N : ℕ) := Config N ((N:ℝ)^Explicit.Oscillation.reach)
  ((N:ℝ)^(2*delta+2*(tinyPower/2))) ((N:ℝ)^(1+2*(tinyPower/2)))

set_option maxHeartbeats 650000 in
theorem path_config (m : onset H ≤ M) (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (b : (q:ℝ) ≤ exp (log (scale M)/10^70)) (ne : j ≠ i)
    (c : (D.pathJoint f:ℝ) ≤ (scale M:ℝ)^(2*delta))
    (w : FourWeights (scale M)) {up : Bool} (W : D.PairWindow up) :
    let N := scale M
    let T := D.longPeriod q N
    ∃ C : LongConfig N, C.actual W.f = ∑ n ∈ Ioc 0 N,
        D.pathEval e i j f w n * W.f ((n:ℝ)/N) ∧
      C.main W.f = ∑ n ∈ Ioc 0 T, D.pathEval e i j f w n * ((N:ℂ)/T * ∫ x : ℝ, W.f x) := by
  intro N T
  let a := e (.inr j)
  have n : 1 ≤ N := by unfold N;have := (onset_room D.large m).1;omega
  obtain ⟨cq,cf⟩ := D.osc_caps a m b c
  refine ⟨⟨D.S.slope a,D.pathBase f,D.S.value D.r a,D.routesLong e i f (longTop N),
    fun r => D.residueLong e i f r,w.u,w.v,w.s,w.t,D.S.slope_pos a,D.path_pos f v,?_,
    osc_size n (D.S.slope_pos a) cq,filter_subset _ _,cq,cf,?_,w.un,w.vn,w.sn,w.tn⟩,?_,?_⟩
  · push_cast; exact D.osc_shift a m
  · intro r hr
    push_cast
    rw [← Nat.cast_mul,← Nat.cast_add,ZMod.isUnit_iff_coprime,mul_assoc]
    exact D.residue_clean e i f j ne hr
  · symm
    simp only [pathEval,Config.actual,Config.eval4]
    rw [mixed_sum]
    apply mixed_congr
    intro r hr d _
    exact D.flag_ap e i j f v u hr d W.f (W.cycle N n)
  · symm
    simp only [pathEval,Config.main,Config.eval4]
    rw [mixed_sum]
    apply mixed_congr
    intro r hr d hd
    rw [← sum_mul]
    exact D.flag_main e i j f v u ne hr (mem_Icc.mp hd).1 (D.path_period e i f n v c hr hd)
      (D.long_period_pos _ _) W.f N
end
end Explicit.Design
