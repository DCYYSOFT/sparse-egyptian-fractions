import Explicit.ControlRect
import Explicit.AnalyticPair
namespace Explicit
open Real Geometry Products Finset Mark Distribution
noncomputable section
namespace Design
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b)

theorem mixed_mean (c : Clear (scale M) p) (g : Mesh) (w : ShortChoice) :
    ∃ C : ℝ, |C-w.target| ≤ 1/10^15 ∧
      |D.pairAvg l m h (fun n => indicator D a n * w.test D (scale M) b n)-C| ≤ 1/10^15 ∧
      D.Rectangles l m h w g C :=
  ⟨D.controlCommon l (D.twoOrder h) w m,D.control_close l _ _ m c,
    D.control_prime l h w m c,D.control_rect l h w g m c⟩

structure LongPair : Prop where
  long : |D.pairAvg l m h (D.longSquare (scale M) a b)-yMain*yMain| ≤ 9/10^14
  longTiny : ∀ i, i = a ∨ i = b → D.pairAvg l m h
    (fun n => D.tinyCount (scale M) i n * D.longSquare (scale M) a b n) ≤ 1/10^15

theorem from_long (c : Clear (scale M) p) (g : Mesh) (v : D.LongPair l m h) :
    D.AnalyticPair l m h g :=
  ⟨D.guard_mean l m h,fun j _ => D.guard_tiny l m h j,D.mixed_mean l m h c g,v.long,v.longTiny⟩
end Design

theorem long_pair_reduction
    (e : ∀ {M p : ℕ} (m : M₀ ≤ M), Clear (scale M) p →
      ∀ D : Design labels dimension p, ∀ a b, ∀ h : a ≠ b, D.LongPair dim_log m h) :
    Goal :=
  analytic_reduction fun m c D a b h g => D.from_long dim_log m h c g (e m c D a b h)
end
end Explicit
