import Explicit.PrimitiveBand
namespace Explicit.Lattice.Rays.Cert
open Real Filter Topology
noncomputable section
def integralCode (A B : ℤ) (P : Poly) : ℤ :=
  6*codeL A B*P.a+10^18*(6*P.b*(B-A)+3*P.c*(B^2-A^2)+2*P.d*(B^3-A^3))
def budget (P : Poly) := 12*|P.a|

theorem integral_error {A B : ℤ} (h : validLog A B (codeL A B)) (P : Poly) :
    |6*10^18*(primitiveAt P B-primitiveAt P A)-integralCode A B P| ≤ (budget P:ℝ) := by
  have a : (0:ℝ) < A := by exact_mod_cast h.1
  have b : (0:ℝ) < B := by exact_mod_cast h.1.trans_le h.2.1
  have u := unit_pos
  have e : log ((B:ℝ)/A) = log ((B:ℝ)/unitScale)-log ((A:ℝ)/unitScale) := by
    rw [← log_div (by positivity) (by positivity),div_div_div_cancel_right₀ u.ne']
  have t := h.bound
  rw [e] at t
  unfold primitiveAt antideriv integralCode budget
  push_cast
  generalize log ((B:ℝ)/unitScale) = y at *
  generalize log ((A:ℝ)/unitScale) = x at *
  have g := mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 6*10^18*|(P.a:ℝ)|)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 6*10^18),← abs_mul,← abs_mul] at g
  refine le_trans (le_of_eq (congrArg abs ?_)) (g.trans_eq ?_)
  · ring
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6*10^18)];ring

structure Result where
  J : ℤ
  E : ℤ
  ok : Bool
def pieceResult (i k : Entry) (A B : ℤ) :=
  let P := net A B i k
  Result.mk (integralCode A B P) (budget P) (P.ok && decide (validLog A B (codeL A B)))

def Claim (i k : Entry) (A B : ℤ) (R : Result) :=
  ∃ y : ℝ, Tendsto (segment i k A B) atTop (𝓝 (factor i k*y)) ∧
    |6*10^18*y-R.J| ≤ (R.E:ℝ)

theorem piece_claim (i k : Entry) (A B : ℤ) (h : (pieceResult i k A B).ok = true) :
    Claim i k A B (pieceResult i k A B) := by
  simp only [pieceResult,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨_,segment_limit _ _ h.2.1 h.2.2.1 h.1,integral_error h.2 _⟩
end
end Explicit.Lattice.Rays.Cert
