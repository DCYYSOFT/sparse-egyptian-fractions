import LargeGaps.ProbeSquare
import LargeGaps.Slope
namespace LargeGaps.Lines.Screen
open Finset
open scoped Classical SchwartzMap ComplexConjugate
noncomputable section
variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] {w c N X : ℕ} {L : Lines ι}
    {H : (κ → ℝ) → ℝ} {ψ : 𝓢(ℝ,ℂ)} (sc : L.Screen w c) (e : κ ↪ ι)

theorem probe_term (v : WindowRange ψ N X) (i : ι) (out : ∀ j, i ≠ e j)
    {S : Finset (Above w)} (f : S → Pick κ)
    (small : pairedCoeff H (Real.log N)⁻¹ f ≠ 0 →
      (L.A i*modulus w*jointMod (underlying _) f)^200 ≤ X) :
    (L.A i:ℂ)*(modulus w).totient * ((pairedCoeff H (Real.log N)⁻¹ f:ℂ) *
      probeAP ψ N X (L.A i*modulus w*jointMod (underlying _) f)
        (L.A i*(sc.restrictTo e).witness f+L.B i)) =
      signedPiece H (Real.log N)⁻¹ f * (primeMass ψ N X +
        ∑ x ∈ charList X, (sc.restrictTo e).residuePhase (L.A i) (L.B i) x f * primeProbe ψ N X x) := by
  by_cases z : pairedCoeff H (Real.log N)⁻¹ f = 0
  · simp [signedPiece,z]
  have a := L.pos i
  have b := modulus_pos w
  have p := joint_pos (underlying_prime S) f
  obtain ⟨m,t⟩ := ((sc.restrictTo e).witness_iff f _).mpr (Nat.ModEq.refl _)
  have co := eval_unit i _ ((sc.clean m i).mul_right (sc.other_unit e f i out t))
  rw [← mul_assoc] at co
  have l := probe_ap v (by positivity) (small z) co
  have k := sc.slope_totient i p (joint_coprime S f)
  rw [← mul_assoc] at k
  rw [k,Nat.cast_mul,Nat.cast_mul,eval] at l
  simp only [residuePhase,ite_mul,zero_mul]
  rw [← l,signedPiece]
  simp only [denom,↓reduceIte]
  have nz : ((jointMod (underlying S) f).totient:ℂ) ≠ 0 :=
    by exact_mod_cast (Nat.totient_pos.mpr p).ne'
  field_simp
end
end LargeGaps.Lines.Screen
