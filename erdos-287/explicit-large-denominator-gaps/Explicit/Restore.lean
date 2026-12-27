import Explicit.Uncut
namespace Explicit.Design
open Geometry Real Finset Mark Distribution
noncomputable section
set_option maxRecDepth 8192
variable {k H p M N : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k}
theorem support_values (N : ℕ) (a : Label k) (j : Entry) :
    D.supportedAt N a (values D N a j) := by
  intro n _ v
  exact of_not_not fun r => v (ite_eq_right r)

theorem support_prime (m : onset H ≤ M) (a : Label k) :
    D.supportedAt (scale M) a (indicator D a) := by
  intro n g v
  exact D.prime_rough m (mem_filter.mp g).1 (of_not_not fun r => v (ite_eq_right r))

theorem support_base (m : onset H ≤ M) (a : Label k) :
    D.supportedAt (scale M) a ((D.actual l m).Y a) := by
  intro n _ v
  by_contra r
  apply v
  change combine (lifted baseInt) (values D (scale M) a) n = 0
  simp [combine,values,U,r]

def pairAvg (m : onset H ≤ M) (h : a ≠ b) (V : ℕ → ℝ) :=
  (D.pairWeights l (scale M) h).raw V / (D.energy m l).K

theorem restore (m : onset H ≤ M) (c : Clear (scale M) p) (h : a ≠ b)
    (j : Entry) (V : ℕ → ℝ) (v : D.supportedAt (scale M) a V) (r : ℝ)
    (d : D.pairAvg l m h (D.discarded (scale M) a b (s j)) ≤ 4/10^37)
    (q : D.pairAvg l m h (D.squareAt (scale M) b (z j) V) ≤ 300000)
    (u : |D.pairAvg l m h (fun n => V n * D.uncut (scale M) b j n)-r| ≤ 97/10^15) :
    |(D.actual l m).W.raw (fun n => V n * values D (scale M) b j n) /
      (D.energy m l).K-r| ≤ 0.0000000000001 := by
  rw [D.pair_raw l m h V _ v (D.support_values _ b j)]
  have kp : 0 < (D.energy m l).K := (D.actual l m).S.kp
  have w := (D.pairWeights l (scale M) h).pair_loss kp
    (fun n => V n * values D (scale M) b j n) (fun n => V n * D.uncut (scale M) b j n)
    _ _ (fun _ g => D.uncut_error m c a b j V v g) d q
  exact (abs_sub_le _ _ _).trans ((add_le_add w u).trans (by norm_num))
end
end Explicit.Design
