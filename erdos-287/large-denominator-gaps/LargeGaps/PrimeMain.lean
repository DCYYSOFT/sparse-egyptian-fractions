import LargeGaps.PrimeSlice
import LargeGaps.Delog
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ)

def primeMain (N : ℕ) :=
  (b-a)*N/(modulus D.w).totient *
    signedMean true (cutoff D.w (N^2)) (D.part 1) (Real.log N)⁻¹

theorem main_prime_limit :
    Tendsto (fun N : ℕ => D.primeMain N * Real.log N ^ (h-1) / N) atTop
      (𝓝 (D.base * oneJ δ h)) := by
  have sz := D.size
  have wd := D.wide
  have wt : (univ : Finset (Fin (h-1))).card + 1 ≤ D.w := by
    rw [card_univ,Fintype.card_fin]
    omega
  have t := (wide_cutoff wt (projected (Fin (h-1)) (Fin 1) (scaleCount h) (reach h))
    (sectionLine D.step) (by linarith [D.upper] : δ ≤ 2) (D.narrow_part 1) true).const_mul
      ((b-a)/(modulus D.w).totient)
  rw [sliced_eq,Fintype.card_fin] at t
  have eq : (b-a)/(modulus D.w).totient * (ratio D.w (h-1) (selector true) * oneJ δ h) =
      D.base * oneJ δ h := by
    change (b-a)/(modulus D.w).totient * (ratio D.w (h-1) 1 * oneJ δ h) = _
    rw [totient_modulus,← div_div,← mul_assoc,div_mul_eq_mul_div,mul_div_assoc,
      ratio_same,Nat.sub_add_cancel (by omega : 1 ≤ h)]
    rfl
  unfold oneJ at eq
  rw [eq] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  unfold primeMain part
  field_simp

theorem prime_of_error (i : Fin h) (hu : 0 < u) (hu' : u < 1)
    (cut : spacing δ h * 2^scaleCount h ≤ u)
    (error : Tendsto (fun N : ℕ => (D.primeLog i N - D.primeMain N) *
      Real.log N ^ (h-1) / N) atTop (𝓝 0)) :
    Tendsto (D.primeMean i) atTop (𝓝 (betaWeight δ h)) := by
  have t := error.add D.main_prime_limit
  rw [zero_add] at t
  obtain ⟨B,hB,sand⟩ := D.log_sandwich i
  apply (D.ratio_limit (D.primeSum i) (oneJ δ h)
    (remove_log _ _ D.left hB (by have := D.size; omega) sand ?_)).congr'
    (EventuallyEq.symm (D.prime_pin i hu hu' cut))
  exact t.congr (fun N => by ring)
end
end LargeGaps.Design
