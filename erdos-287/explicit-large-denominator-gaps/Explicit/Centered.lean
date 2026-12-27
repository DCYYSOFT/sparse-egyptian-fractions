import Explicit.Probability
import Explicit.GapSquare
namespace Explicit
open Finset
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*}
namespace Probability
variable (P : Probability Ω)

def center (Z : Ω → ℝ) (i : Ω) := Z i - P.avg Z
def means (Z : Ω → Vertex → ℝ) (x : Vertex) := P.avg (fun i => Z i x)
def centeredHat (Z : Ω → Vertex → ℝ) (i : Ω) (j : Freq) :=
  hat (Z i) j - hat (P.means Z) j

theorem hat_zero (X : Vertex → ℝ) : (hat X 0).re = volume X := by
  unfold hat phase volume
  simp only [mul_zero,show ZMod.stdAddChar (0 : Freq) = 1 by simp,mul_one]
  rw [← Complex.ofReal_sum,← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.ofReal_re]

theorem center_zero (Z : Ω → Vertex → ℝ) : P.avg (fun i => (P.centeredHat Z i 0).re) = 0 := by
  simp only [centeredHat,Complex.sub_re,hat_zero,volume]
  simp_rw [div_eq_inv_mul]
  rw [P.sub,P.const,P.scale,P.swap]
  exact sub_self _

theorem hat_sub (X Y : Vertex → ℝ) (j : Freq) :
    hat (fun x => X x-Y x) j = hat X j - hat Y j := by
  simp only [hat,Complex.ofReal_sub,sub_mul,sum_sub_distrib,sub_div]

theorem centered_eq (Z : Ω → Vertex → ℝ) (i : Ω) (j : Freq) :
    P.centeredHat Z i j = hat (fun x => P.center (fun n => Z n x) i) j :=
  (hat_sub _ _ _).symm

theorem centered_difference (Y C : Ω → Vertex → ℝ) (i : Ω) (j : Freq) :
    P.centeredHat (fun n x => Y n x - C n x) i j =
    P.centeredHat Y i j - P.centeredHat C i j := by
  have z : P.means (fun n x => Y n x - C n x) = fun x => P.means Y x - P.means C x := by
    funext x
    exact P.sub _ _
  rw [centeredHat,z,hat_sub,hat_sub,centeredHat,centeredHat]
  abel
end Probability
end
end Explicit
