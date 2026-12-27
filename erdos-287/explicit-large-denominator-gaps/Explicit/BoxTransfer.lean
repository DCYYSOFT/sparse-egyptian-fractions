import Explicit.BoxSection
namespace Explicit.Design
open Geometry Real Products Distribution Finset
noncomputable section
variable {k H p M d : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem box_algebra (m : onset H ≤ M) (a : Label k) (ws : List Window) :
    let N := scale M
    let u := D.endpoint a N D.start
    let v := D.endpoint a N D.stop
    D.boxFactor a N ws * D.primeMain l (D.oneOrder a) N / (D.energy m l).J =
      D.common l m a * (log N/(v-u) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, coeff ws n) := by
  intro N u v
  have w : v-u = D.S.slope a*(D.width*N) := by unfold u v endpoint width;ring
  have r := (exp_pos _).trans D.endpoints.1
  have z := D.log_pos_scale m
  have b := D.S.slope_pos a
  have y := Nat.totient_pos.mpr (D.base_pos a)
  have j : 0 < (D.energy m l).J := (D.actual l m).S.jp
  have q := scale_pos D.large m
  rw [w,common,primeFactor,boxFactor]
  unfold u v N
  field_simp

theorem box_transfer (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k) (g : Mesh)
    (x : Fin d → g.cells) (lo : 2 ≤ d) (hi : d ≤ 2*10^70) :
    let N := scale M
    |(D.weights l N).raw (fun n => coeff (g.box N x) (D.F n a))/(D.energy m l).J -
      D.common l m a * g.volumeBox x| ≤ 3/√(log N) := by
  intro N
  let J := (D.energy m l).J
  have u : 0 < J := (D.actual l m).S.jp
  have v : 0 < √(log N) := sqrt_pos.mpr (D.log_pos_scale m)
  refine (abs_sub_le _ (D.boxFactor a N (g.box N x) * D.primeMain l (D.oneOrder a) N / J) _).trans ?_
  have h := D.box_limit l m c a g x lo hi
  have b := relative_box D.large m (D.relative_all m l J (by simp [J]))
  have t := (mul_le_mul_of_nonneg_right h v.le).trans b
  rw [← sub_div,abs_div,abs_of_pos u,box_algebra,← mul_sub,abs_mul]
  refine le_trans (add_le_add (b := 1/√(log N)) ?_ (mul_le_mul (D.common_bound l m a)
    (g.box_section D l m a x lo hi) (abs_nonneg _) (by norm_num))) ?_
  · exact (div_le_iff₀ u).mpr (by
      rw [div_mul_eq_mul_div,le_div_iff₀ v,one_mul]; exact t)
  · unfold N; exact le_of_eq (by ring)
end
end Explicit.Design
