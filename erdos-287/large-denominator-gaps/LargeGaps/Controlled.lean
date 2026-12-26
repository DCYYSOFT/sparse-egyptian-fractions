import LargeGaps.Variation
namespace LargeGaps
open Finset

def Controlled (m Q : ℕ) (L X Y : Finset ℕ) (B : ℝ) (z : ℂ) : Prop :=
  ∀ K : ℝ, (∀ z', Block m Q L X Y z' → ‖z'‖ ≤ K) → ‖z‖ ≤ 2*B*K

theorem controlled_sum {m Q q : ℕ} [NeZero q] (hm : m ∣ q) (hq : q ≤ Q)
    {L X Y : Finset ℕ} (S : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (a : ℕ × ℕ → ZMod q) (b : ℕ → ZMod q) (c : ZMod q)
    (f : ℕ × ℕ → ℕ → ℂ) (v : ℕ → ℂ)
    (sub : S ⊆ L ×ˢ X) (y : U ⊆ Y) (hc : IsUnit c)
    (A : ∀ i ∈ S, a i * i.2 = c * i.1) (D : ∀ j ∈ U, b j * j = 1)
    (V : ∀ j ∈ U, ‖v j‖ ≤ 1) {J : ℕ} (jp : 0 < J)
    (win : ∀ j ∈ U, J ≤ j ∧ j < 2*J) {B : ℝ} (bp : 0 < B)
    (start : ∀ i ∈ S, ‖f i J‖ ≤ B)
    (diff : ∀ i ∈ S, ∀ t ∈ range J, ‖f i (J+t+1)-f i (J+t)‖ ≤ B/J) :
    Controlled m Q L X Y B (∑ i ∈ S, ∑ j ∈ U, f i j * (v j * ZMod.stdAddChar (a i * b j))) := by
  intro K bound
  apply variation S U jp win f (fun i j => v j * ZMod.stdAddChar (a i * b j)) bp start diff
  intro w T hT hw
  exact bound _ ⟨q,inferInstance,hm,hq,S,T,a,b,c,w,v,sub,hT.trans y,hc,A,
    fun j hj => D _ (hT hj),hw,fun j hj => V _ (hT hj),rfl⟩

theorem Controlled.fourth {m Q : ℕ} {L X Y : Finset ℕ} {B : ℝ} {z : ℂ}
    (h : Controlled m Q L X Y B z) :
    ‖z‖^4 ≤ ((2*B)^4 * (((L.card*X.card:ℕ):ℝ)^2 * Q)) *
      ((products L X m:ℝ)*energy Y m) := by
  let K := ((L.card*X.card:ℕ):ℝ)^2 * Q * ((products L X m:ℝ)*energy Y m)
  have e := h (Real.sqrt (Real.sqrt K)) (by
    intro u hu
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hu.fourth)
  apply (pow_le_pow_left₀ (norm_nonneg _) e 4).trans
  rw [mul_pow, show 4 = 2*2 by decide,pow_mul (Real.sqrt _),
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (show 0 ≤ K by unfold K; positivity)]
  exact le_of_eq (mul_assoc _ _ _).symm
end LargeGaps
