import Explicit.MeshBridge
namespace Explicit
open Geometry Mark Distribution Products Real
noncomputable section

structure Cross {k H p N : ℕ} {D : Design k H p} (T : RawTests D N) : Prop where
  yy : ∀ a b, a ≠ b → |T.W.raw (fun n => T.Y a n*T.Y b n)/T.S.K-T.y*T.y| ≤ 0.0000000000001
  uz : ∀ a b, a ≠ b → ∀ i j, control j →
    |T.W.raw (fun n => T.U a i n*T.U b j n)/T.S.K-T.main i*T.main j| ≤ 0.0000000000001
  xz : ∀ a b, a ≠ b → ∀ j, control j →
    |T.W.raw (fun n => indicator D a n*T.U b j n)/T.S.K-T.main j| ≤ 0.0000000000001

theorem mesh_reduction (g : Mesh)
    (first : meshFirst g (1000*dimension)) (second : meshSecond g (1000*dimension))
    (cross : ∀ {M p : ℕ} (m : M₀ ≤ M), Clear (scale M) p →
      ∀ D : Design labels dimension p, Cross (D.actual dim_log m)) : Goal := by
  apply reduce_tests
  intro M m
  obtain ⟨p,h,c⟩ := uniform_prime dim_ten m
  refine ⟨p,h,fun D => ?_⟩
  have q := cross m c D
  have v := first_transfer g D dim_log m c label_ceiling first
  exact ⟨main_bound,y_bound.1,D.low_test dim_log m c,v,
    fun a => plain_of_mean (D.actual dim_log m) a (v a),
    second_transfer g D dim_log m c label_ceiling second,q.yy,q.uz,q.xz⟩
end
end Explicit
