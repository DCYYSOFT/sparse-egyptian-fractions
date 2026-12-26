import LargeGaps.ProbeTerm
namespace LargeGaps.Lines.Screen
open Finset
open scoped Classical SchwartzMap
noncomputable section
variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] {w c N X : ℕ} {L : Lines ι}
    {H : (κ → ℝ) → ℝ} {ψ : 𝓢(ℝ,ℂ)} (sc : L.Screen w c) (e : κ ↪ ι) {s : ℝ}

theorem probe_identity (v : WindowRange ψ N X) (i : ι) (out : ∀ j, i ≠ e j)
    (hn : 1 < N) (b : (L.B i)^2 ≤ X) (hs : s ≤ 2) (h : narrow H s)
    (small : ∀ f : cutoff w (N^2) → Pick κ, pairedCoeff H (Real.log N)⁻¹ f ≠ 0 →
      (L.A i*modulus w*jointMod (underlying _) f)^200 ≤ X) :
    (L.A i:ℂ)*(modulus w).totient *
       (L.restrictTo e).probeSquare w c (L.A i) (L.B i) H ψ N X -
      (signedMean true (cutoff w (N^2)) H (Real.log N)⁻¹:ℂ)*primeMass ψ N X =
    ∑ x ∈ charList X, (∑ f : cutoff w (N^2) → Pick κ,
      (sc.restrictTo e).residuePhase (L.A i) (L.B i) x f *
        signedPiece H (Real.log N)⁻¹ f) * primeProbe ψ N X x := by
  rw [(sc.restrictTo e).probe_expand v hn (L.pos i) b hs h,mul_sum]
  simp_rw [fun f => sc.probe_term e v i out f (small f),mul_add]
  rw [sum_add_distrib]
  have a : (signedMean true (cutoff w (N^2)) H (Real.log N)⁻¹:ℂ) =
      ∑ f : cutoff w (N^2) → Pick κ, signedPiece H (Real.log N)⁻¹ f := by
    simp only [signedMean,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,signedPiece,pairedCoeff]
  rw [a,sum_mul,add_sub_cancel_left]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro f _
  ring
end
end LargeGaps.Lines.Screen
