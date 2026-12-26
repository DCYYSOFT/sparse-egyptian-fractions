import LargeGaps.Paired
import LargeGaps.LcmInput
namespace LargeGaps
open Finset
open scoped SchwartzMap

def PairInput (f : 𝓢(ℝ, ℂ)) (N P R₀ F : ℝ) (B : ℕ) (z : ℂ) : Prop :=
  ∃ (b : ℝ) (σ : ℤ) (r R : ℕ) (c : (m : ℕ) → ZMod (r*m))
    (M L : Finset ℕ) (u v s t : ℕ → ℂ),
    |(-2*Real.pi)*b| ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
    0 < r ∧ 0 < R ∧ 2*(r:ℝ) ≤ R₀ ∧ 2*r*N ≤ F*R ∧
    M ⊆ Icc 1 (⌊P⌋₊^2) ∧ bounded L B ∧
    (∀ m ∈ M, IsUnit (c m)) ∧
    (∀ x ∈ Icc 1 ⌊P⌋₊, ‖u x‖ ≤ 1) ∧ (∀ y ∈ Icc 1 ⌊P⌋₊, ‖v y‖ ≤ 1) ∧
    (∀ x ∈ Icc 1 ⌊P⌋₊, ‖s x‖ ≤ 1) ∧ (∀ y ∈ Icc 1 ⌊P⌋₊, ‖t y‖ ≤ 1) ∧
    z = paired f b N σ r R ⌊P⌋₊ c M L u v s t

theorem normalize_pair {f : 𝓢(ℝ, ℂ)} {N P R₀ F K : ℝ} {B : ℕ} {z : ℂ}
    (pp : 0 < P) (bound : ⌊P⌋₊^2 ≤ B) (kp : 0 < K)
    (dv : ∀ m : ℕ, m ≤ B → (m.divisors.card:ℝ)^2 ≤ K)
    (h : PairInput f N P R₀ F B z) : LcmInput f N P R₀ F B (z/K) := by
  obtain ⟨b,σ,r,R,c,M,L,u,v,s,t,hb,hs,rp,rr,up,budget,sub,l,unit,un,vn,sn,tn,rfl⟩ := h
  have m : bounded M B := fun i hi =>
    ⟨(mem_Icc.mp (sub hi)).1,(mem_Icc.mp (sub hi)).2.trans bound⟩
  refine ⟨b,σ,r,R,c,M,L,fun i => lcm_weight ⌊P⌋₊ s t i / K,u,v,hb,hs,rp,rr,up,budget,
    m,l,?_,unit,?_,un,vn,?_⟩
  · intro i hi
    have e := Nat.cast_le (α := ℝ) |>.mpr (mem_Icc.mp (sub hi)).2
    rw [Nat.cast_pow] at e
    exact e.trans (pow_le_pow_left₀ (by positivity) (Nat.floor_le pp.le) 2)
  · intro i hi
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg kp.le,div_le_iff₀ kp,one_mul]
    exact (lcm_weight_bound (m i hi).1 s t sn tn).trans (dv _ (m i hi).2)
  · rw [paired_eq f b N σ r R _ c M L u v s t sub K kp,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr kp.ne')]
end LargeGaps
