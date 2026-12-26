import LargeGaps.Box
namespace LargeGaps
open Finset
open scoped SchwartzMap

def BoxSum (f : 𝓢(ℝ, ℂ)) (b A σ : ℝ) (m Q : ℕ) (L X Y : Finset ℕ) (z : ℂ) : Prop :=
  ∃ (q : ℕ) (_h : NeZero q), m ∣ q ∧ q ≤ Q ∧
  ∃ (S : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (a : ℕ × ℕ → ZMod q) (d : ℕ → ZMod q) (c : ZMod q)
    (w : ℕ × ℕ → ℂ) (v : ℕ → ℂ),
    S ⊆ L ×ˢ X ∧ U ⊆ Y ∧ IsUnit c ∧
    (∀ i ∈ S, a i * i.2 = c * i.1) ∧ (∀ j ∈ U, d j * j = 1) ∧
    (∀ i ∈ S, ‖w i‖ ≤ 1) ∧ (∀ j ∈ U, ‖v j‖ ≤ 1) ∧
    z = ∑ i ∈ S, ∑ j ∈ U, (w i * amp f b A σ m i j) *
      (v j * ZMod.stdAddChar (a i * d j))

theorem box_control (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b A σ M X H : ℝ} {m Q J : ℕ} {L V Y : Finset ℕ} {z : ℂ},
    |(-2*Real.pi)*b| ≤ 1 → 0 < A → |σ| = 1 → 0 < M → 0 < X → 0 < H → 0 < J →
    M ≤ m → (m:ℝ) ≤ 2*M → (∀ x ∈ V, X ≤ x ∧ (x:ℝ) ≤ 2*X) →
    (∀ l ∈ L, H ≤ l) → (∀ j ∈ Y, J ≤ j ∧ j < 2*J) →
    BoxSum f b A σ m Q L V Y z →
    let W := A/(M*X*J)
    Controlled m Q L V Y (W*(C/(1+H*W/8)^k)) z := by
  obtain ⟨C,hc,h⟩ := amp_bound f k
  refine ⟨C,hc,?_⟩
  intro b A σ M X H m Q J L V Y z hb ap hs mp xp hp jp hm hm' hx hl hy hz W
  obtain ⟨q,hq,div,capq,S,U,a,d,c,w,v,s,u,unit,r,t,wn,vn,rfl⟩ := hz
  have one (i : ℕ × ℕ) (hi : i ∈ S) :=
    h (i := i) hb ap hs mp xp hp jp hm hm' (hx _ (mem_product.mp (s hi)).2).1
      (hx _ (mem_product.mp (s hi)).2).2 (hl _ (mem_product.mp (s hi)).1)
  have wp : 0 < W := by unfold W; positivity
  apply controlled_sum div capq S U a d c (fun i j => w i * amp f b A σ m i j)
    v s u unit r t vn jp (fun j hj => hy _ (u hj)) (by positivity)
  · intro i hi
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (wn i hi)).trans (one i hi).1
  · intro i hi l hlt
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (wn i hi)).trans ((one i hi).2 l hlt)
end LargeGaps
