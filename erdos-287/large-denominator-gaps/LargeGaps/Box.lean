import LargeGaps.Difference
import LargeGaps.Scale
import LargeGaps.Smooth
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def amp (f : 𝓢(ℝ, ℂ)) (b A σ : ℝ) (m : ℕ) (i : ℕ × ℕ) (y : ℝ) :=
  mult (kernel f b) (A/(m*i.2)) (σ*i.1*(A/(m*i.2))) y

theorem amp_bound (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b A σ M X H : ℝ} {m J : ℕ} {i : ℕ × ℕ},
    |(-2*Real.pi)*b| ≤ 1 → 0 < A → |σ| = 1 → 0 < M → 0 < X → 0 < H → 0 < J →
    M ≤ m → (m:ℝ) ≤ 2*M → X ≤ i.2 → (i.2:ℝ) ≤ 2*X → H ≤ i.1 →
    let W := A/(M*X*J)
    let B := W*(C/(1+H*W/8)^k)
    ‖amp f b A σ m i J‖ ≤ B ∧
    ∀ t ∈ range J, ‖amp f b A σ m i ((J+t+1:ℕ):ℝ)-amp f b A σ m i ((J+t:ℕ):ℝ)‖ ≤ B/J := by
  obtain ⟨C,hc,h⟩ := mult_differences f k
  refine ⟨C,hc,?_⟩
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
end
end LargeGaps
