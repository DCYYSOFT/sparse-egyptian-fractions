import LargeGaps.CountMode
import LargeGaps.Expansion
import LargeGaps.PairInput
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

structure Config (N : ℕ) (P R₀ F : ℝ) where
  A : ℕ
  R : ℕ
  B : ℤ
  M : Finset ℕ
  n : ℕ → ℤ
  u : ℕ → ℂ
  v : ℕ → ℂ
  s : ℕ → ℂ
  t : ℕ → ℂ
  ap : 0 < A
  rp : 0 < R
  shift : |(-2*Real.pi)*(B/((A:ℝ)*N))| ≤ 1
  size : R*⌊P⌋₊^4 ≤ N^2
  moduli : M ⊆ Icc 1 (⌊P⌋₊^2)
  capQ : 2*((A*R:ℕ):ℝ) ≤ R₀
  capF : 2*((A*R:ℕ):ℝ)*N ≤ F*R
  unit : ∀ m ∈ M, IsUnit ((A:ZMod (A*R*m))*(n m)+B)
  un : ∀ x ∈ Icc 1 ⌊P⌋₊, ‖u x‖ ≤ 1
  vn : ∀ x ∈ Icc 1 ⌊P⌋₊, ‖v x‖ ≤ 1
  sn : ∀ x ∈ Icc 1 ⌊P⌋₊, ‖s x‖ ≤ 1
  tn : ∀ x ∈ Icc 1 ⌊P⌋₊, ‖t x‖ ≤ 1

namespace Config
variable {N : ℕ} {P R₀ F : ℝ} (D : Config N P R₀ F)
def cls (m : ℕ) : ZMod (D.A*D.R*m) := D.A*(D.n m)+D.B
def eval4 := expand_four ⌊P⌋₊ D.M D.u D.v D.s D.t
def actual (f : 𝓢(ℝ, ℂ)) := D.eval4 fun m d => apSum f D.A (D.R*m) d D.B (D.n m) N
def main (f : 𝓢(ℝ, ℂ)) := D.eval4 (mainTerm f N D.A D.R)
def osc (f : 𝓢(ℝ, ℂ)) (σ : ℤ) := D.eval4 (signedSum f N D.A D.R D.B D.cls σ)

theorem input (f : 𝓢(ℝ, ℂ)) {σ : ℤ} (hs : σ = 1 ∨ σ = -1) :
    PairInput f N P R₀ F (N^4) (D.osc f σ) :=
  ⟨D.B/((D.A:ℝ)*N),σ,D.A*D.R,D.R,D.cls,D.M,Icc 1 (N^4),D.u,D.v,D.s,D.t,
    D.shift,hs,Nat.mul_pos D.ap D.rp,D.rp,D.capQ,D.capF,D.moduli,
    fun _ e => mem_Icc.mp e,D.unit,D.un,D.vn,D.sn,D.tn,rfl⟩

theorem small {m d : ℕ} (hm : m ∈ D.M) (hd : d ∈ Icc 1 (⌊P⌋₊^2)) :
    D.R*m*d ≤ N^2 := by
  apply le_trans _ D.size
  rw [mul_assoc,show (4:ℕ) = 2+2 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (mem_Icc.mp (D.moduli hm)).2 (mem_Icc.mp hd).2)
end Config
end
end LargeGaps
