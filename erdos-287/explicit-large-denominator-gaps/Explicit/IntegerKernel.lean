import Explicit.MixedSum
namespace Explicit.Lattice.Rays
open Mark
noncomputable section
def iShape (i j k l : ℤ) :=
  let x := max (k-l+j+i) 0
  let y := max (k-l+j-i) 0
  96*k*j*i-4*(x^3-y^3)+min (2*i) x^3

def iClamped (i j k l : ℤ) := iShape (max i 0) (max j 0) (max k 0) (max l 0)
def iModel := network iClamped
def num4 (i k : Entry) : ℤ :=
  10^9*iModel (first i) (second i) (first k) (second k)
def den4 (i k : Entry) : ℤ :=
  96*(first i:ℤ)*second i*first k*second k

theorem iShape_cast (i j k l : ℤ) :
    (iShape i j k l:ℝ) = 96*shape (1/96) i j k l := by
  unfold iShape shape
  dsimp only
  push_cast
  ring

theorem iModel_cast (i j k l : ℤ) :
    (iModel i j k l:ℝ) = 96*model i j k l := by
  unfold iModel model density network iClamped clamped
  dsimp only
  rw [iShape_cast]
  push_cast
  rfl

theorem den_pos (i k : Entry) : 0 < den4 i k := by
  have a : 0 < first i := by have := intervals i;omega
  have b : 0 < second i := by have := intervals i;omega
  have c : 0 < first k := by have := intervals k;omega
  have d : 0 < second k := by have := intervals k;omega
  unfold den4
  positivity

theorem num_cast (i k : Entry) : plainValue i k = (num4 i k:ℝ)/den4 i k := by
  unfold plainValue inverse4 num4 den4 s z
  push_cast
  rw [iModel_cast]
  push_cast
  unfold model
  rw [density_div _ _ _ _ _ (by norm_num)]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  ring
end
end Explicit.Lattice.Rays
