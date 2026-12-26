import LargeGaps.ModeSum
namespace LargeGaps
open Finset
open scoped SchwartzMap

def LcmInput (f : 𝓢(ℝ, ℂ)) (N P R₀ F : ℝ) (B : ℕ) (z : ℂ) : Prop :=
  ∃ (b : ℝ) (σ : ℤ) (r R : ℕ) (c : (m : ℕ) → ZMod (r*m))
    (M L : Finset ℕ) (w u v : ℕ → ℂ),
    |(-2*Real.pi)*b| ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
    0 < r ∧ 0 < R ∧ 2*(r:ℝ) ≤ R₀ ∧ 2*r*N ≤ F*R ∧
    bounded M B ∧ bounded L B ∧ (∀ m ∈ M, (m:ℝ) ≤ P^2) ∧
    (∀ m ∈ M, IsUnit (c m)) ∧ (∀ m ∈ M, ‖w m‖ ≤ 1) ∧
    (∀ x ∈ Icc 1 ⌊P⌋₊, ‖u x‖ ≤ 1) ∧ (∀ y ∈ Icc 1 ⌊P⌋₊, ‖v y‖ ≤ 1) ∧
    z = lcm_modes f b N σ r R ⌊P⌋₊ c M L w u v

theorem lcm_region {f : 𝓢(ℝ, ℂ)} {N P R₀ F : ℝ} {B : ℕ} {z : ℂ}
    (np : 0 < N) (pp : 0 < P) (bound : ⌊P⌋₊ ≤ B) (fp : 0 < F)
    (h : LcmInput f N P R₀ F B z) :
    ∃ a : ℕ → ℕ → ℂ, ‖z‖ ≤ (∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, ‖a g t‖) ∧
      ∀ g ∈ Icc 1 ⌊P⌋₊, ∀ t ∈ Icc 1 ⌊P⌋₊, Region f P (g*t:ℝ) R₀ F B (a g t) := by
  obtain ⟨b,σ,r,R,c,M,L,w,u,v,hb,hs,rp,rr,up,budget,hm,hl,mm,unit,wn,un,vn,rfl⟩ := h
  refine ⟨common_modes f b N σ r R ⌊P⌋₊ c M L w u v,
    modes_bound ..,fun g hg t ht => ?_⟩
  have gp : 0 < g := (mem_Icc.mp hg).1
  have tp : 0 < t := (mem_Icc.mp ht).1
  let X := Icc 1 (⌊P⌋₊/(g*t))
  have small : bounded X B := fun x hx =>
    ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans ((Nat.div_le_self ..).trans bound)⟩
  have mem (x) (hx : x ∈ X) : g*t*x ∈ Icc 1 ⌊P⌋₊ := by
    apply mem_Icc.mpr
    refine ⟨Nat.mul_pos (Nat.mul_pos gp tp) (mem_Icc.mp hx).1,?_⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos gp tp)).mp (mem_Icc.mp hx).2
  have size (x) (hx : x ∈ X) : (x:ℝ) ≤ P/(g*t) := by
    rw [le_div_iff₀' (by positivity)]
    apply le_trans _ (Nat.floor_le pp.le)
    exact_mod_cast (mem_Icc.mp (mem x hx)).2
  apply mode_region f b N P (g*t) R₀ F σ B r R (g*t^2) c M L X X w
    (fun x => u (g*t*x)) (fun y => v (g*t*y)) hb np hs rp rr (by positivity) up _
    hm hl small small mm size size unit wn (fun x hx => un _ (mem x hx))
    (fun y hy => vn _ (mem y hy))
  push_cast
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast tp
  field_simp
  nlinarith [le_mul_of_one_le_right (show 0 ≤ F*R by positivity) one]
end LargeGaps
