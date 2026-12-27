import Explicit.EffectiveBox
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
theorem bundle {dim J₀ : ℕ} (large : 10000 ≤ dim) (ll : 1940400 ≤ Real.log dim)
    (onsetJ : Explicit.onset dim ≤ J₀) (f : 𝓢(ℝ, ℂ)) {K : ℝ} (win : WindowBound f K) :
    let N := Explicit.scale J₀
    let k : ℕ := 4
    let η := Explicit.Oscillation.tinyPower
    ∃ C : ℝ, C = 2*(16*((K+K)+(K+K)))^4 ∧ 0 < C ∧ ∀ (P R₀ F : ℝ) (v : ℕ → ℕ → ℝ),
    1 ≤ P → 0 ≤ R₀ → 0 ≤ F →
    (∀ g ∈ Icc 1 ⌊P⌋₊, ∀ t ∈ Icc 1 ⌊P⌋₊, Dyadic f P (g*t:ℝ) R₀ F (N^k) (v g t)) →
    (∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, v g t) ≤
    Real.sqrt (Real.sqrt (C*((N:ℝ)^η)^2*(P^11*F+R₀*P^14))) * (1+Real.log P)^2 := by
  intro N k η
  obtain ⟨C,eqC,hc,e⟩ := Effective.box_estimate large ll onsetJ f win
  refine ⟨2*C,by rw [eqC],by positivity,?_⟩
  intro P R₀ F v pp rp fp data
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
end
end LargeGaps.Effective
