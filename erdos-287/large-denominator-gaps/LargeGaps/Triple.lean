import LargeGaps.Lift
import LargeGaps.Average
namespace LargeGaps
open Finset

/-- Modulus-dependent summation sets and weights. Only the denominator
factors must be units. -/
def Block (m Q : ℕ) (L X Y : Finset ℕ) (z : ℂ) : Prop :=
  ∃ (q : ℕ) (_h : NeZero q), m ∣ q ∧ q ≤ Q ∧
  ∃ (S : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (a : ℕ × ℕ → ZMod q) (b : ℕ → ZMod q) (c : ZMod q)
    (w : ℕ × ℕ → ℂ) (v : ℕ → ℂ),
    S ⊆ L ×ˢ X ∧ U ⊆ Y ∧ IsUnit c ∧
    (∀ i ∈ S, a i * i.2 = c * i.1) ∧ (∀ j ∈ U, b j * j = 1) ∧
    (∀ i ∈ S, ‖w i‖ ≤ 1) ∧ (∀ j ∈ U, ‖v j‖ ≤ 1) ∧
    z = ∑ i ∈ S, w i * ∑ j ∈ U, v j * ZMod.stdAddChar (a i * b j)

theorem Block.fourth {m Q : ℕ} {L X Y : Finset ℕ} {z : ℂ} (h : Block m Q L X Y z) :
    ‖z‖ ^ 4 ≤ ((L.card*X.card:ℕ):ℝ)^2 * Q * ((products L X m:ℝ)*energy Y m) := by
  obtain ⟨q,hq,hm,hQ,S,U,a,b,c,w,v,sub,y,hc,A,B,W,V,rfl⟩ := h
  have px := product_lift hm L X S sub a c hc A
  have py := inverse_lift hm Y U y b B
  have card : S.card ≤ L.card*X.card := by simpa using card_le_card sub
  have pos (α : Type) (T : Finset α) (f : α → ZMod q) : 0 ≤ pairs T f := by
    rw [pairs_card];positivity
  have u := pos _ S a
  have r := pos _ (U ×ˢ U) (fun j => b j.1-b j.2)
  apply (joint S U a b w v W V).trans
  rw [show ((L.card*X.card:ℕ):ℝ)^2 * Q * ((products L X m:ℝ)*energy Y m) =
    ((L.card*X.card:ℕ):ℝ)^2 * ((energy Y m:ℝ) * (Q * (products L X m:ℝ))) by ring]
  gcongr

theorem mean_fourth (M L X Y : Finset ℕ) (Q T : ℕ) (z : ℕ → ℂ)
    (block : ∀ m ∈ M, Block m Q L X Y (z m))
    (pc : ∑ m ∈ M, products L X m ≤ (M.card*(L.card*X.card)+(L.card*X.card)^2)*T)
    (pe : ∑ m ∈ M, energy Y m ≤ (M.card*Y.card^2+Y.card^4)*T) :
    (∑ m ∈ M, ‖z m‖)^4 ≤
      (M.card:ℝ)^2 * ((((L.card*X.card:ℕ):ℝ)^2 * Q) *
        (((((M.card*(L.card*X.card)+(L.card*X.card)^2)*T):ℕ):ℝ) *
         ((((M.card*Y.card^2+Y.card^4)*T):ℕ):ℝ))) := by
  apply (average M (fun i => ‖z i‖) (fun i => products L X i) (fun i => energy Y i)
    (((L.card*X.card:ℕ):ℝ)^2 * Q) (by positivity) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun m hm => (block m hm).fourth)).trans
  rw [← Nat.cast_sum,← Nat.cast_sum]
  gcongr
end LargeGaps
