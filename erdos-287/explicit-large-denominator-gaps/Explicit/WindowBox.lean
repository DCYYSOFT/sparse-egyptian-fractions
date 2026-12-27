import Explicit.WindowAmplitude
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
theorem amp_bound (f : 𝓢(ℝ, ℂ)) (k : ℕ) (hk : k+1 ≤ 12) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)+(K+K) ∧ 0 < C ∧ ∀ {b A σ M X H : ℝ} {m J : ℕ} {i : ℕ × ℕ},
    |(-2*Real.pi)*b| ≤ 1 → 0 < A → |σ| = 1 → 0 < M → 0 < X → 0 < H → 0 < J →
    M ≤ m → (m:ℝ) ≤ 2*M → X ≤ i.2 → (i.2:ℝ) ≤ 2*X → H ≤ i.1 →
    let W := A/(M*X*J)
    let B := W*(C/(1+H*W/8)^k)
    ‖amp f b A σ m i J‖ ≤ B ∧
    ∀ t ∈ range J, ‖amp f b A σ m i ((J+t+1:ℕ):ℝ)-amp f b A σ m i ((J+t:ℕ):ℝ)‖ ≤ B/J := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.mult_differences f k hk w
  refine ⟨C,by rw [eqC],hc,?_⟩
  intro b A σ M X H m J i hb ap hs mp xp hp jp hm hm' hx hx' hi W B
  have hl : H ≤ |σ*i.1| := by simpa [abs_mul,hs] using hi
  have wp : 0 < W := by unfold W; positivity
  obtain ⟨u,v⟩ := h b hb (A/(m*i.2)) (σ*i.1*(A/(m*i.2))) W (H*W/8) J
    (by positivity) wp (by positivity) (fun y hy =>
      box_scale mp xp (by positivity) ap hp hm hm' hx hx' hy.1 hy.2 hl)
  refine ⟨u,fun t ht => ?_⟩
  have e := mem_range.mp ht
  unfold amp
  rw [Nat.cast_add,Nat.cast_one]
  apply v
  · exact_mod_cast Nat.le_add_right J t
  · exact_mod_cast (show J+t+1 ≤ 2*J by omega)
theorem box_control (f : 𝓢(ℝ, ℂ)) (k : ℕ) (hk : k+1 ≤ 12) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)+(K+K) ∧ 0 < C ∧ ∀ {b A σ M X H : ℝ} {m Q J : ℕ} {L V Y : Finset ℕ} {z : ℂ},
    |(-2*Real.pi)*b| ≤ 1 → 0 < A → |σ| = 1 → 0 < M → 0 < X → 0 < H → 0 < J →
    M ≤ m → (m:ℝ) ≤ 2*M → (∀ x ∈ V, X ≤ x ∧ (x:ℝ) ≤ 2*X) →
    (∀ l ∈ L, H ≤ l) → (∀ j ∈ Y, J ≤ j ∧ j < 2*J) →
    BoxSum f b A σ m Q L V Y z →
    let W := A/(M*X*J)
    Controlled m Q L V Y (W*(C/(1+H*W/8)^k)) z := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.amp_bound f k hk w
  refine ⟨C,by rw [eqC],hc,?_⟩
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
end
end LargeGaps.Effective
