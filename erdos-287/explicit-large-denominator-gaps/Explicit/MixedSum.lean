import Explicit.SingleSelect
namespace Explicit.Lattice.Rays
open Finset Mark Filter
noncomputable section
variable {i k : Entry} {m n j : ℕ}

theorem shifted_bound (v : 0 < j) (q : Fine m) (a : 5 ≤ i.val) (p : n ∈ band m i)
    (k : Entry) : |shifted i k j m n-mixed i k (n/m)| ≤ 16/10^12 := by
  have t := (band_range q.pos a p).2.1
  have h := piece_bound v q a p k
  have e := h 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have f := h n 0 t (Nat.zero_le _)
  have g := h 0 n (Nat.zero_le _) t
  have l := h n n t t
  have u (x : SeqR) : forward 0 x = x := by funext z;simp [forward]
  simp only [u,Nat.cast_zero,zero_div] at e f g
  have y := scale_sample m (m-n)
  have w (x : SeqR) : Sampled (combined i j m n x) := y.2.2.2 _ _ _
  have z (x : SeqR) : Sampled (fun s => combined i j m n s x) := y.2.2.1 _ _ _
  rw [shifted,sampled_diff (w _),sampled_diff (z _),sampled_diff (z _),mixed,abs_le]
  constructor <;> linarith only [abs_le.mp e,abs_le.mp f,abs_le.mp g,abs_le.mp l]

def mixedSum (i k : Entry) (m : ℕ) := weighted m i (fun n => mixed i k (n/m))

theorem mixed_bound (v : 0 < j) (a : 5 ≤ i.val) (b : k.val < 5) :
    ∀ᶠ m in atTop, |mean i k j m-mixedSum i k m| ≤ 32/10^12 := by
  filter_upwards [fine_eventually,band_bound a] with m q u
  rw [single_select q a b,mixedSum]
  exact (weighted_diff _ _ (fun _ h => shifted_bound v q a h k)).trans (by linarith)
end
end Explicit.Lattice.Rays
