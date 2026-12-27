import Explicit.Onset
namespace Explicit
open Geometry Sieve
structure Design (k H p : ℕ) where
  size : 26*k = H
  large : 10000 ≤ H
  excluded : p ≠ 1 → p.Prime ∧ H^2 < p
  S : Placement k (K H)
  av : S.Avoids (2*H)
  sep : apart p S.points
  r : ℕ
  range_r : r < globalProduct S.D
  comp : S.compatible r
  c : ℕ
  range_c : c < S.modulus H
  safe : ∀ n, n ≡ c [MOD S.modulus H] → ∀ q : ℕ, q.Prime →
    q ∣ S.modulus H → ∀ a, ¬q ∣ S.slope a*n+S.value r a

namespace Design
variable {k H p : ℕ}
theorem exists_design (h : 10000 ≤ H) (l : 1000 ≤ Real.log H) (m : 26*k = H)
    (t : p ≠ 1 → p.Prime ∧ H^2 < p) : Nonempty (Design k H p) := by
  obtain ⟨S,av,sep⟩ := choose_placement h l t m
  obtain ⟨r,b,c⟩ := S.offset (S.edge_coprime av) (S.edge_unit av)
  have f : S.compatible r := by simpa using c 0
  obtain ⟨a,u,v⟩ := S.safe_class av m f
  exact ⟨⟨m,h,t,S,av,sep,r,b,f,a,u,v⟩⟩

variable (D : Design k H p)
def P := globalProduct D.S.D
def modulus := D.S.modulus H
def F (n : ℕ) (a : Label k) := D.S.slope a*n + D.S.value D.r a
theorem P_pos : 0 < D.P := D.S.total_pos
theorem coprime : p.Coprime D.modulus := Q_omit D.excluded D.sep

theorem bounds (a : Label k) :
    (D.modulus:ℝ) < Real.exp ((H:ℝ)^5) ∧
    (D.S.slope a:ℝ) < Real.exp ((H:ℝ)^5) ∧
    (D.S.value D.r a:ℝ) < Real.exp ((H:ℝ)^5) ∧
    (↑(40000000*K H*D.P:ℕ):ℝ) < Real.exp ((H:ℝ)^5) := by
  have h := D.large
  have b := K_ten h
  have q := D.S.modulus_bound D.size (by omega) (by omega)
  have t := exp_bound h
  have w := (width_bound h D.size D.S)
  have u : 0 < K H * globalProduct D.S.D := Nat.mul_pos D.S.pos D.S.total_pos
  refine ⟨(Nat.cast_le.mpr q).trans_lt t, (Nat.cast_le.mpr ?_).trans_lt t,
    (Nat.cast_le.mpr ?_).trans_lt t,(Nat.cast_le.mpr w).trans_lt t⟩
  · exact (D.S.slope_bound a).trans (by linarith)
  · exact (D.S.intercept_bound D.range_r a).trans (by linarith)
end Design
end Explicit
