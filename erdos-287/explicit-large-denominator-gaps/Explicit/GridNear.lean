import Explicit.ObservableGrid
namespace Explicit.Mark.Observable
open Real Geometry Products Distribution
noncomputable section
set_option maxRecDepth 8192
variable {k H p M n : ℕ} (o : Observable) (g : Mesh) (D : Design k H p)

theorem approx_close (m : onset H ≤ M) (a : Label k) (t : n ∈ D.grid (scale M))
    (s : Squarefree (D.F n a)) :
    |o.original D (scale M) a n-o.approxAt g D (scale M) a n| ≤ exp (-(10:ℝ)^197) := by
  by_cases r : rough (scale M) (D.F n a)
  · have v := D.log_pos_scale m
    have h := D.coord_large m (Finset.mem_filter.mp t).1 a
    have u : 1 < D.F n a := by
      rw [coord,lt_div_iff₀ v] at h
      exact_mod_cast (log_pos_iff (Nat.cast_nonneg _)).mp
        (show 0 < log (D.F n a) by linarith)
    have b := log_le_log (Nat.cast_pos.mpr (D.positive n a))
      (D.image_upper m (Finset.mem_filter.mp t).1 a).le
    rw [log_mul (scale_pos D.large m).ne' (exp_pos _).ne',log_exp] at b
    have z : log (D.F n a) ≤ 2*log (scale M) := by linarith [D.window_log m]
    have y := Nat.mul_pos (by decide : 0 < 1000) D.dim_pos
    rw [approxAt,box_exact g _ _ v u z r s,indicator]
    by_cases q : (D.F n a).Prime
    · have e : U (1000*H) (scale M) (D.F n a) = primeValue := funext (at_prime y q h r)
      rw [ite_eq_left q,ite_eq_left q,mul_one,add_zero,original,e,sub_self,abs_zero]
      exact (exp_pos _).le
    · rw [ite_eq_right q,ite_eq_right q,mul_zero,zero_add]
      exact o.mesh_error g y (D.positive n a) r (layer_size (D.positive n a) z v r)
  · rw [o.original_zero D a r,o.approx_zero g D m a t r,sub_self,abs_zero]
    exact (exp_pos _).le

theorem clean_close (m : onset H ≤ M) (a : Label k) (t : n ∈ D.grid (scale M)) :
    |clean D a (o.original D (scale M) a) n-clean D a (o.approxAt g D (scale M) a) n|
      ≤ exp (-(10:ℝ)^197) := by
  unfold clean
  split
  · exact o.approx_close g D m a t (by assumption)
  · rw [sub_self,abs_zero];exact (exp_pos _).le
end
end Explicit.Mark.Observable
