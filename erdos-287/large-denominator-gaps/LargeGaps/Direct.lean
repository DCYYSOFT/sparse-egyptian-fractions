import LargeGaps.Segment
import LargeGaps.ResidueSum
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def direct (f : 𝓢(ℝ, ℂ)) (b A σ : ℝ) (r : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (u v : ℕ → ℕ → ℂ) (p : Quad) :=
  if h : r*p.1 ≠ 0 then
    letI : NeZero (r*p.1) := ⟨h⟩
    residue f b A σ p.1 (c p.1) (u p.1) (v p.1) p.2.1 p.2.2.1 p.2.2.2
  else 0

theorem direct_region (f : 𝓢(ℝ, ℂ)) (b A σ P Z R₀ F : ℝ) (N r : ℕ)
    (M L X Y : Finset ℕ) (c : (m : ℕ) → ZMod (r*m)) (u v : ℕ → ℕ → ℂ)
    (hb : |(-2*Real.pi)*b| ≤ 1) (ap : 0 < A) (hs : |σ| = 1) (rp : 0 < r)
    (up : 2*(r:ℝ) ≤ R₀) (budget : 2*r*A ≤ F/Z)
    (hm : bounded M N) (hl : bounded L N) (hx : bounded X N) (hy : bounded Y N)
    (mm : ∀ m ∈ M, (m:ℝ) ≤ P^2) (xx : ∀ x ∈ X, (x:ℝ) ≤ P/Z)
    (yy : ∀ y ∈ Y, (y:ℝ) ≤ P/Z) (unit : ∀ m ∈ M, IsUnit (c m))
    (un : ∀ m ∈ M, ∀ x ∈ X, ‖u m x‖ ≤ 1) (vn : ∀ m ∈ M, ∀ y ∈ Y, ‖v m y‖ ≤ 1) :
    Region f P Z R₀ F N (∑ i ∈ M ×ˢ L ×ˢ X ×ˢ Y, direct f b A σ r c u v i) := by
  refine ⟨b,A,σ,r,M,L,X,Y,direct f b A σ r c u v,hb,ap,hs,rp,up,budget,
    hm,hl,hx,hy,mm,xx,yy,?_,rfl⟩
  intro m h D V U _ sv su Q q
  have nz := (Nat.mul_pos rp (hm m h).1).ne'
  let : NeZero (r*m) := ⟨nz⟩
  simp only [direct,dite_eq_left nz]
  exact residue_sum f b A σ m Q (c m) (u m) (v m) D V U (dvd_mul_left m r)
    q (unit m h) (fun i hi => un m h i (sv hi)) (fun i hi => vn m h i (su hi))
end
end LargeGaps
