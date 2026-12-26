import LargeGaps.BoxEstimate
import LargeGaps.HarmonicSum
import LargeGaps.BlockBudget
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap

def Dyadic (f : 𝓢(ℝ, ℂ)) (P Z R₀ F : ℝ) (capN : ℕ) (v : ℝ) : Prop :=
  v = 0 ∨ ∃ (b A σ R : ℝ) (M H X Y Q : ℕ) (D L V U : Finset ℕ) (z : ℕ → ℂ),
    |(-2*Real.pi)*b| ≤ 1 ∧ 0 < A ∧ |σ| = 1 ∧ 0 < R ∧
    0 < M ∧ 0 < H ∧ 0 < X ∧ 0 < Y ∧ (Q:ℝ) ≤ R*M ∧
    Inside D M ∧ Inside L H ∧ Inside V X ∧ Inside U Y ∧
    bounded L capN ∧ bounded V capN ∧ bounded U capN ∧
    (∀ m ∈ D, BoxSum f b A σ m Q L V U (z m)) ∧
    R ≤ R₀ ∧ R*A ≤ F/Z ∧ (M:ℝ) ≤ P^2 ∧ (X:ℝ) ≤ P/Z ∧ (Y:ℝ) ≤ P/Z ∧
    v = ∑ m ∈ D, ‖z m‖

theorem bundle (f : 𝓢(ℝ, ℂ)) {η : ℝ} (he : 0 < η) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (P R₀ F : ℝ) (v : ℕ → ℕ → ℝ),
    1 ≤ P → 0 ≤ R₀ → 0 ≤ F →
    (∀ g ∈ Icc 1 ⌊P⌋₊, ∀ t ∈ Icc 1 ⌊P⌋₊, Dyadic f P (g*t:ℝ) R₀ F (N^k) (v g t)) →
    (∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, v g t) ≤
    Real.sqrt (Real.sqrt (C*((N:ℝ)^η)^2*(P^11*F+R₀*P^14))) * (1+Real.log P)^2 := by
  obtain ⟨C,hc,h⟩ := box_estimate f he k
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with N e P R₀ F v pp rp fp data
  have p : 0 < P := by linarith
  apply harmonic_sum pp (by positivity)
  intro g hg t ht
  have zp : 1 ≤ (g:ℝ)*t := by
    exact_mod_cast one_le_mul_of_one_le_of_one_le (mem_Icc.mp hg).1 (mem_Icc.mp ht).1
  rcases data g hg t ht with zero|⟨b,A,σ,R,M,H,X,Y,Q,D,L,V,U,z,hb,ap,hs,r,
    mp,hp,xp,yp,q,d,l,w,u,bl,bv,bu,box,up,a,m,x,y,eq⟩
  · rw [zero,zero_pow (by decide : (4:ℕ) ≠ 0)]
    positivity
  rw [eq]
  apply (e hb ap hs r mp hp xp yp q d l w u bl bv bu box).trans
  have j := block_budget p zp (by positivity) (by positivity) (by positivity) ap r m x y a
  apply le_trans _ (show C*((N:ℝ)^η)^2*
      (2*(P^11*F+R*P^14)/((g:ℝ)*t)^4) ≤ _ from ?_)
  · apply le_trans _ (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ C*((N:ℝ)^η)^2))
    exact le_of_eq (by ring)
  · rw [← mul_div_assoc,← mul_assoc,show C*((N:ℝ)^η)^2*2 = 2*C*((N:ℝ)^η)^2 by ring]
    gcongr
end LargeGaps
