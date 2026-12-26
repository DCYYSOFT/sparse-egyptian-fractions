import LargeGaps.Trilinear
import LargeGaps.Controlled
namespace LargeGaps
open Filter Finset

theorem smooth_trilinear {η : ℝ} (ep : 0 < η) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (M L X Y : Finset ℕ) (Q : ℕ) (B : ℝ) (z : ℕ → ℂ),
    bounded L (N^k) → bounded X (N^k) → bounded Y (N^k) →
    (∀ m ∈ M, Controlled m Q L X Y B (z m)) →
    (∑ m ∈ M, ‖z m‖)^4 ≤
      (M.card:ℝ)^2 * (((2*B)^4 * (((L.card*X.card:ℕ):ℝ)^2 * Q)) *
        (((((M.card*(L.card*X.card)+(L.card*X.card)^2):ℕ):ℝ) * (N:ℝ)^η) *
         ((((M.card*Y.card^2+Y.card^4):ℕ):ℝ) * (N:ℝ)^η))) := by
  filter_upwards [cap ep (2+k*4),eventually_ge_atTop 2] with N a n
  obtain ⟨T,tp,hT⟩ := a
  intro M L X Y Q B z l x y h
  have top : 4*(N^k)^4 ≤ N^(2+k*4) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (show 2^2 ≤ N^2 from Nat.pow_le_pow_left n 2)
  obtain ⟨u,v⟩ := counts (one_le_pow₀ (by omega : 1 ≤ N) : 1 ≤ N^k)
    (fun i e => hT i (e.trans top)) M L X Y l x y
  apply (average M (fun i => ‖z i‖) (fun i => products L X i) (fun i => energy Y i)
    ((2*B)^4 * (((L.card*X.card:ℕ):ℝ)^2 * Q)) (by positivity) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun m hm => (h m hm).fourth)).trans
  rw [← Nat.cast_sum,← Nat.cast_sum]
  have a1 := Nat.cast_le (α := ℝ) |>.mpr u
  have a2 := Nat.cast_le (α := ℝ) |>.mpr v
  rw [Nat.cast_mul] at a1 a2
  gcongr
  · exact a1.trans (by gcongr)
  · exact a2.trans (by gcongr)
end LargeGaps
