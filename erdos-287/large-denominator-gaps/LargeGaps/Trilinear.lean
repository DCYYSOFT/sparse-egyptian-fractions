import LargeGaps.Triple
import LargeGaps.Cap
namespace LargeGaps
open Filter Finset

def bounded (S : Finset ℕ) (B : ℕ) := ∀ i ∈ S, 0 < i ∧ i ≤ B

theorem counts {B T : ℕ} (bp : 1 ≤ B) (hT : ∀ n : ℕ, n ≤ 4*B^4 → n.divisors.card ≤ T)
    (M L X Y : Finset ℕ) (l : bounded L B) (x : bounded X B) (y : bounded Y B) :
    (∑ m ∈ M, products L X m) ≤ (M.card*(L.card*X.card)+(L.card*X.card)^2)*T ∧
    (∑ m ∈ M, energy Y m) ≤ (M.card*Y.card^2+Y.card^4)*T := by
  have up (z) (hz : z ∈ L ×ˢ X) : 0 < z.1*z.2 ∧ z.1*z.2 ≤ B^2 := by
    obtain ⟨a,b⟩ := mem_product.mp hz
    rw [sq]
    exact ⟨Nat.mul_pos (l _ a).1 (x _ b).1,Nat.mul_le_mul (l _ a).2 (x _ b).2⟩
  have b2 : B^2 ≤ B^4 := Nat.pow_le_pow_right bp (by decide)
  have b3 : B^3 ≤ B^4 := Nat.pow_le_pow_right bp (by decide)
  constructor
  · unfold products
    apply le_trans (product_average M L X T (fun z hz => (up z hz).1) ?_ ?_)
    · exact le_of_eq (by ring)
    · exact fun z hz => hT _ ((up z hz).2.trans (by omega))
    · intro z hz w hw _
      have a := (up z hz).2
      have b := (up w hw).2
      exact hT _ (by omega)
  · have h (z) (hz : z ∈ Y ×ˢ Y) : z.1+z.2 ≤ 2*B ∧ z.1*z.2 ≤ B^2 := by
      obtain ⟨a,b⟩ := mem_product.mp hz
      rw [sq]
      exact ⟨by linarith [(y _ a).2,(y _ b).2], Nat.mul_le_mul (y _ a).2 (y _ b).2⟩
    apply energy_bound M Y T (fun z hz => (y z hz).1)
    · intro z hz
      apply hT
      have e := Nat.pow_le_pow_left (h z hz).2 2
      rw [← pow_mul, show 2*2 = 4 by decide] at e
      omega
    · intro z hz _
      obtain ⟨a,b⟩ := mem_product.mp hz
      have u := Nat.mul_le_mul (h _ a).1 (h _ b).2
      have v := Nat.mul_le_mul (h _ b).1 (h _ a).2
      rw [show 2*B*B^2 = 2*B^3 by ring] at u v
      apply hT
      unfold lhs rhs
      omega

theorem trilinear {η : ℝ} (ep : 0 < η) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (M L X Y : Finset ℕ) (Q : ℕ) (z : ℕ → ℂ),
    bounded L (N^k) → bounded X (N^k) → bounded Y (N^k) →
    (∀ m ∈ M, Block m Q L X Y (z m)) →
    (∑ m ∈ M, ‖z m‖)^4 ≤
      (M.card:ℝ)^2 * ((((L.card*X.card:ℕ):ℝ)^2 * Q) *
        (((((M.card*(L.card*X.card)+(L.card*X.card)^2):ℕ):ℝ) * (N:ℝ)^η) *
         ((((M.card*Y.card^2+Y.card^4):ℕ):ℝ) * (N:ℝ)^η))) := by
  filter_upwards [cap ep (2+k*4),eventually_ge_atTop 2] with N a n
  obtain ⟨T,tp,hT⟩ := a
  intro M L X Y Q z l x y h
  have top : 4*(N^k)^4 ≤ N^(2+k*4) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (show 2^2 ≤ N^2 from Nat.pow_le_pow_left n 2)
  obtain ⟨u,v⟩ := counts (one_le_pow₀ (by omega : 1 ≤ N) : 1 ≤ N^k)
    (fun i e => hT i (e.trans top)) M L X Y l x y
  apply (mean_fourth M L X Y Q T z h u v).trans
  push_cast
  gcongr
end LargeGaps
