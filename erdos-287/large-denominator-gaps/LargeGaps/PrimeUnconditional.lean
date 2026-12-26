import LargeGaps.BandLimit
namespace LargeGaps.Design
open Filter
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ)

theorem prime_unconditional (i : Fin h) (hw : 12*(h-1) ≤ D.w) (hs : δ ≤ 1/1000)
    (hu : 0 < u) (hu' : u < 1) (cut : spacing δ h * 2^scaleCount h ≤ u) :
    Tendsto (D.primeMean i) atTop (𝓝 (betaWeight δ h)) := by
  apply D.prime_of_error i hu hu' cut
  have p := D.line_pos i
  have eq : D.factorLimit * (L.A i*b-L.A i*a) / D.lineScale i = D.base * oneJ δ h := by
    have t := sub_pos.mpr D.room
    have c := Nat.totient_pos.mpr (modulus_pos D.w)
    have v := L.pos i
    unfold factorLimit lineScale
    rw [← mul_sub]
    field_simp
  have m := ((D.scaled_limit i hw hs).div_const (D.lineScale i)).sub D.main_prime_limit
  rw [eq,sub_self] at m
  apply m.congr
  intro N
  simp only [scaledLog,mul_div_cancel_left₀ _ p.ne',sub_mul,sub_div]
end
end LargeGaps.Design
