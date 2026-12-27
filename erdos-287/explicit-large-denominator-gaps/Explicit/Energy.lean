import Explicit.Fractions
namespace Explicit
open Real
noncomputable section
variable {Ω : Type*} {k H : ℕ}
structure Energy (H : ℕ) where
  base : ℝ
  pos : 0 < base
  profile : Profile H
  i : ℝ
  j : ℝ
  t : ℝ
  ci : Concentrated i
  cj : Concentrated j
  ct : Concentrated t

namespace Energy
variable (E : Energy H)
def I := E.base * E.i
def J := E.base * E.j * E.profile.beta
def K := E.base * E.t * E.profile.beta^2

theorem ip : 0 < E.I := mul_pos E.pos E.ci.pos

theorem bp (m : 26*k = H) (p : 0 < k) (l : 1940400 ≤ log H) :
    0 < E.profile.beta := by
  by_contra! h
  have t := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k)
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 0.999999999999999999) h)
  linarith [E.profile.large m p l]

theorem ratio : E.J/E.I = E.j*E.profile.beta/E.i := by
  unfold I J
  have := E.pos
  have := E.ci.pos
  field_simp

def scales (m : 26*k = H) (p : 0 < k) (l : 1940400 ≤ log H)
    (W : Weights Ω) (h : |W.mass/E.I-1| ≤ 0.000000000000000001) : Scales W k where
  pos := by exact_mod_cast p
  I := E.I
  J := E.J
  K := E.K
  ip := E.ip
  jp := mul_pos (mul_pos E.pos E.cj.pos) (E.bp m p l)
  kp := mul_pos (mul_pos E.pos E.ct.pos) (pow_pos (E.bp m p l) 2)
  corr := by
    have t : E.K*E.I/E.J^2 = E.t*E.i/E.j^2 := by
      unfold I J K
      have := E.pos
      have := E.cj.pos
      have := E.bp m p l
      field_simp
    rw [t]
    exact E.ci.corr E.cj E.ct
  norm := h
  size := by
    rw [E.ratio]
    exact (E.profile.large m p l).trans (mul_le_mul_of_nonneg_left
      (E.ci.beta E.cj (E.bp m p l).le E.profile.tiny).1 (Nat.cast_nonneg _))
  small := by
    rw [E.ratio]
    exact (E.ci.beta E.cj (E.bp m p l).le E.profile.tiny).2
end Energy
end
end Explicit
