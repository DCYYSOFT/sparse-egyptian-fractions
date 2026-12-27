import Explicit.PlainMean
namespace Explicit.Mark
open Real Geometry Distribution Products
noncomputable section
variable {k H p M : ℕ} (g : Mesh) (D : Design k H p) (l : 1940400 ≤ log H)

def meshFirst (j : ℕ) := ∀ i, |(Observable.one i).meshMain g j-main i| ≤ 8/10^14
def meshSecond (j : ℕ) := ∀ i r, |(Observable.two i r).meshMain g j-entry i r| ≤ 17/10^8

theorem first_transfer (m : onset H ≤ M) (c : Clear (scale M) p)
    (y : (k:ℝ) ≤ exp 2800000) (h : meshFirst g (1000*H)) (a : Label k) (i : Entry) :
    let T := D.actual l m
    |T.W.raw (T.U a i)/T.S.J - T.main i| ≤ 0.0000000000001 := by
  intro T
  have u := h i
  have b : |(Observable.one i).meshMain g (1000*H)| ≤ 2500 := by
    have v := abs_le.mp (main_bound i)
    exact abs_le.mpr (by constructor <;> linarith only [v,(abs_le.mp u).1,(abs_le.mp u).2])
  have w := (Observable.one i).discrete_transfer g D l m c y a b
  exact (abs_sub_le _ _ _).trans ((add_le_add w u).trans (by norm_num))

theorem second_transfer (m : onset H ≤ M) (c : Clear (scale M) p)
    (y : (k:ℝ) ≤ exp 2800000) (h : meshSecond g (1000*H)) (a : Label k) (i r : Entry) :
    let T := D.actual l m
    |T.W.raw (fun n => T.U a i n*T.U a r n)/T.S.J-entry i r| ≤ 0.00000018 := by
  intro T
  have u := h i r
  have b : |(Observable.two i r).meshMain g (1000*H)| ≤ 2500 := by
    have v := abs_le.mp (entry_bound i r)
    exact abs_le.mpr (by constructor <;> linarith only [v,(abs_le.mp u).1,(abs_le.mp u).2])
  have w := (Observable.two i r).discrete_transfer g D l m c y a b
  exact (abs_sub_le _ _ _).trans ((add_le_add w u).trans (by norm_num))
end
end Explicit.Mark
