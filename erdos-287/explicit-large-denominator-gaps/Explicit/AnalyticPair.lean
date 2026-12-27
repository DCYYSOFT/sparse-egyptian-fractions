import Explicit.LongLoss
import Explicit.ShortTransfer
namespace Explicit
open Real Geometry Products Finset Mark Distribution
noncomputable section
namespace Design
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b) (g : Mesh)

structure AnalyticPair : Prop where
  guard : ∀ (j : Entry) (x : ℝ), x = s j ∨ x = Mark.z j →
    D.pairAvg l m h (D.guardSquare (scale M) a b x) ≤ 10^80
  guardTiny : ∀ j, control j → D.pairAvg l m h
    (fun n => D.tinyCount (scale M) b n * D.guardSquare (scale M) a b (s j) n) ≤ 4/10^37
  mixed : ∀ w : ShortChoice, ∃ C : ℝ, |C-w.target| ≤ 1/10^15 ∧
    |D.pairAvg l m h (fun n => indicator D a n * w.test D (scale M) b n)-C| ≤ 1/10^15 ∧
    D.Rectangles l m h w g C
  long : |D.pairAvg l m h (D.longSquare (scale M) a b)-yMain*yMain| ≤ 9/10^14
  longTiny : ∀ i, i = a ∨ i = b → D.pairAvg l m h
    (fun n => D.tinyCount (scale M) i n * D.longSquare (scale M) a b n) ≤ 1/10^15

theorem analytic_cross (c : Clear (scale M) p)
    (e : ∀ a b, ∀ h : a ≠ b, D.AnalyticPair l m h g) :
    Cross (D.actual l m) :=
  D.pair_bridge l m c g
    (fun a b h => D.short_transfer l m h g
      (fun j x r => (D.guard_bound l m h x).trans ((e a b h).guard j x r)) (e a b h).mixed)
    (fun a b h j t => (D.discard_bound l m h (s j)).trans ((e a b h).guardTiny j t))
    (fun a b h => D.long_loss l m h c (e a b h).long (e a b h).longTiny)
end Design

theorem analytic_reduction
    (e : ∀ {M p : ℕ} (m : M₀ ≤ M), Clear (scale M) p →
      ∀ D : Design labels dimension p, ∀ a b, ∀ h : a ≠ b, ∀ g : Mesh,
        D.AnalyticPair dim_log m h g) : Goal := by
  obtain ⟨g⟩ := mesh_exists
  exact cross_reduction fun m c D => D.analytic_cross dim_log m g c (fun a b h => e m c D a b h g)
end
end Explicit
