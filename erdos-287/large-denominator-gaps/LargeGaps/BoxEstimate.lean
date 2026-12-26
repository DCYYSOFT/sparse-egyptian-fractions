import LargeGaps.BoxSum
import LargeGaps.Compress
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap

def Inside (s : Finset ℕ) (a : ℕ) := ∀ i ∈ s, a ≤ i ∧ i < 2*a

theorem Inside.card {s : Finset ℕ} {a : ℕ} (h : Inside s a) : s.card ≤ a := by
  have sub : s ⊆ Ico a (2*a) := fun i hi => mem_Ico.mpr (h i hi)
  apply (card_le_card sub).trans
  rw [Nat.card_Ico]
  omega

theorem box_estimate (f : 𝓢(ℝ, ℂ)) {η : ℝ} (he : 0 < η) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {b A σ R : ℝ} {M H X Y Q : ℕ} {D L V U : Finset ℕ} {z : ℕ → ℂ},
    |(-2*Real.pi)*b| ≤ 1 → 0 < A → |σ| = 1 → 0 < R →
    0 < M → 0 < H → 0 < X → 0 < Y → (Q:ℝ) ≤ R*M →
    Inside D M → Inside L H → Inside V X → Inside U Y →
    bounded L (N^k) → bounded V (N^k) → bounded U (N^k) →
    (∀ m ∈ D, BoxSum f b A σ m Q L V U (z m)) →
    let W := A/((M:ℝ)*X*Y)
    (∑ m ∈ D, ‖z m‖)^4 ≤ C * ((N:ℝ)^η)^2 * R * (M:ℝ)^3 * (X:ℝ)^3 *
      (Y:ℝ)^2 * (M+(Y:ℝ)^2) * (M*W+X) := by
  obtain ⟨C,hc,h⟩ := box_control f 1
  refine ⟨(16*C)^4,by positivity,?_⟩
  filter_upwards [smooth_trilinear he k] with N e
  intro b A σ R M H X Y Q D L V U z hb ap hs rp mp hp xp yp hq d l v u bl bx by' blocks W
  have wp : 0 < W := by unfold W; positivity
  have sm := e D L V U Q (W*(C/(1+H*W/8))) z bl bx by' (by
    intro m hm
    simpa only [pow_one,Nat.cast_mul] using h (M := M) (X := X) (H := H) (J := Y)
      hb ap hs (by positivity) (by positivity) (by positivity) yp
      (by exact_mod_cast (d m hm).1) (by exact_mod_cast (d m hm).2.le)
      (fun x hx => ⟨by exact_mod_cast (v x hx).1,by exact_mod_cast (v x hx).2.le⟩)
      (fun t ht => by exact_mod_cast (l t ht).1) u (blocks m hm))
  apply sm.trans
  apply le_trans _ (compress (M := M) (H := H) (X := X) (Y := Y) (T := (N:ℝ)^η)
    (by positivity) (by positivity) (by positivity) (by positivity) wp rp hc (by positivity))
  push_cast
  have dc := d.card
  have lc := l.card
  have vc := v.card
  have uc := u.card
  gcongr
end LargeGaps
