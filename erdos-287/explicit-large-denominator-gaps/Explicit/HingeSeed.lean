import Explicit.HingeEval
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
def initial := along a^2*along b^2*along c^2*along d^2

theorem initial_value (A B C D : ℤ) :
    value initial (A,B,C,D) =
      ((A+1).toNat:ℝ)*(B+1).toNat*(C+1).toNat*(D+1).toNat := by
  rw [initial,mul_comm,value_square (by decide) _ D (by
    intro k t
    simp [d,axis_abc,show D-k ≠ 0 by omega])]
  by_cases h : 0 ≤ D
  · simp [d,axis_abc,Int.toNat_of_nonneg h];ac_rfl
  · rw [show (D+1).toNat = 0 by omega];simp

theorem stable_seed : stable seed 0 initial := by
  rintro n ⟨A,B,C,D⟩ h
  rw [initial_value,total]
  cases n with
  | zero =>
    change A+B+C+D < 2*(0:ℕ)-0 at h
    have e : (A+1).toNat = 0 ∨ (B+1).toNat = 0 ∨ (C+1).toNat = 0 ∨ (D+1).toNat = 0 := by omega
    rcases e with e|e|e|e <;> simp [e]
  | succ n =>
    rw [sum_range_succ']
    simp [atPoint,seed,hinge]

variable {F : Family} {P : Op} {l : ℤ} {v : Point}
theorem stable.vanish (p : stable F l P) {x : Point} (t : mass x < -l) : value P x = 0 := by
  rw [← p 0 _ (by simpa using t)]
  simp [total]

theorem stable.cut (p : stable F l P) (h : 0 ≤ v) {k : ℤ} (u : 0 ≤ k)
    (t : 2 ≤ mass v+k) : stable (Rays.cut v F) (l+k) ((1-ray v)*P) := by
  intro n x e
  rw [sub_mul,one_mul,show P-ray v*P = P+-(ray v*P) from sub_eq_add_neg _ _,
    value_add,value_neg,value_ray]
  cases n with
  | zero =>
    rw [p.vanish (by omega),p.vanish (by rw [map_sub];omega)]
    simp [total]
  | succ n =>
    rw [total_cut h,p (n+1) x (by omega),p n (x-v) (by rw [map_sub];omega),sub_eq_add_neg]

theorem stable.grow (p : stable F l P) (h : 0 ≤ v) (u : 0 < grade v)
    (t : 2 ≤ mass v) : stable (Rays.grow v F) l (along v*P) := by
  intro n x e
  induction n generalizing x with
  | zero =>
    rw [total,sum_range_zero]
    symm
    apply along_induction u (act P atom)
    intro k
    apply p.vanish
    rw [map_sub,map_nsmul]
    exact (sub_le_self _ (nsmul_nonneg (by omega : 0 ≤ mass v) k)).trans_lt (by simpa using e)
  | succ n ih =>
    rw [total_grow h,p _ x e,ih (x-v) (by rw [map_sub];omega)]
    exact (along_step u (act P atom) x).symm
end
end Explicit.Lattice.Rays
