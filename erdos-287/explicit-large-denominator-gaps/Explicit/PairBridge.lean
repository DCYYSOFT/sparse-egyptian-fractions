import Explicit.ShortMean
namespace Explicit.Design
open Geometry Real Products Mark Distribution
noncomputable section
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M)

theorem pair_bridge (c : Clear (scale M) p) (g : Mesh)
    (short : ∀ a b, ∀ h : a ≠ b, D.ShortMean l m h g)
    (small : ∀ a b, ∀ h : a ≠ b, ∀ j, control j →
      D.pairAvg l m h (D.discarded (scale M) a b (s j)) ≤ 4/10^37)
    (long : ∀ a b, ∀ h : a ≠ b,
      |D.pairAvg l m h (fun n => (D.actual l m).Y a n * (D.actual l m).Y b n) -
        yMain*yMain| ≤ 0.0000000000001) : Cross (D.actual l m) := by
  constructor
  · intro a b h
    rw [D.pair_raw l m h _ _ (D.support_base l m a) (D.support_base l m b)]
    exact long a b h
  · intro a b h i j u
    exact D.restore l m c h j _ (D.support_values _ a i) _ (small a b h j u)
      (D.square_values l m h (short a b h) u i) (D.mixed_values l m h (short a b h) u i)
  · intro a b h j u
    exact D.restore l m c h j _ (D.support_prime m a) _ (small a b h j u)
      (D.square_prime l m h (short a b h) u)
      (((short a b h).prime ⟨j,u,false⟩).trans (by norm_num : (4:ℝ)/10^14 ≤ 97/10^15))
end
end Explicit.Design
