import Explicit.ControlEstimate
namespace Explicit.Design
open Geometry LargeGaps Real Filter Mark Finset Distribution
noncomputable section
variable {k H p M q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (w : ShortChoice)

include D e in
theorem mark_totient (m : onset H ≤ M) (c : Clear (scale M) p)
    (u : q ∈ w.markSet (scale M)) :
    |(q:ℝ)/q.totient-1| ≤ 1/10^40 ∧ 0 < q := by
  by_cases a : q = 1
  · subst q;norm_num
  obtain ⟨b,_,v⟩ := w.mark_scale D m c (e (.inr 0)) u a
  have r : (10:ℝ)^40 ≤ q-1 := by
    linarith only [v,Products.room D.large m,level_room D.large m]
  have x : 0 < (q:ℝ)-1 := by linarith
  rw [Nat.totient_prime b,Nat.cast_sub b.one_le,Nat.cast_one,div_sub_one x.ne',
    sub_sub_cancel,abs_of_pos (by positivity)]
  exact ⟨one_div_le_one_div_of_le (by norm_num) r,b.pos⟩

theorem mark_close (m : onset H ≤ M) (c : Clear (scale M) p)
    (u : q ∈ w.markSet (scale M)) :
    |D.normalMark l e w m q/q.totient - (1/(q:ℝ))*w.baseEnergy (1000*H)| ≤
      (1/(q:ℝ))*(2/10^18) := by
  let X := D.normalMark l e w m q
  let V := w.baseEnergy (1000*H)
  have v : |V| ≤ 101 := w.base_bound D.smooth_order
  have a : |omitRatio p-1| ≤ 1/10^20 := D.omit_bound l
  have b : |(omitRatio p-1)*V| ≤ 1/10^20*101 := by
    rw [abs_mul]; exact mul_le_mul a v (abs_nonneg _) (by norm_num)
  have g : 10^100*|X-omitRatio p*V| ≤ omitRatio p := D.normal_estimate l e w m c u
  have t : |X-V| ≤ 15/10^19 := by
    rw [sub_mul,one_mul] at b
    linarith only [g,(abs_le.mp a).2,b,abs_sub_le X (omitRatio p*V) V]
  have x : |X| ≤ 102 := by linarith [abs_sub_abs_le_abs_sub X V]
  obtain ⟨y,z⟩ := D.mark_totient e w m c u
  have j := mul_le_mul y x (abs_nonneg _) (by norm_num)
  rw [← abs_mul,sub_mul,one_mul] at j
  have f : |q/(q.totient:ℝ)*X-V| ≤ 2/10^18 := by
    linarith only [abs_sub_le (q/(q.totient:ℝ)*X) X V,j,t]
  have yq : (0:ℝ) < q := by positivity
  have eq : D.normalMark l e w m q/q.totient - (1/(q:ℝ))*w.baseEnergy (1000*H) =
      1/(q:ℝ)*(q/(q.totient:ℝ)*X-V) := by
    unfold X V
    field_simp
  rw [eq,abs_mul,abs_of_pos (by positivity : 0 < 1/(q:ℝ))]
  exact mul_le_mul_of_nonneg_left f (by positivity)
end
end Explicit.Design
