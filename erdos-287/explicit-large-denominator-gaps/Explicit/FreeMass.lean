import Explicit.Unsnapped
namespace Explicit.Lattice
open Real Finset Products Mark Filter Topology
noncomputable section
variable (o : Observable) (g : Mesh) {m j : ℕ}

def freeMass (j m : ℕ) :=
  o.eval primeValue + ∑ d ∈ Icc 2 (2*10^70), freeLayer o j m d

theorem free_close_total (p : 0 < j) (h : 0 < m) :
    |freeMass o j m-meshMass o g j m| ≤ 1/10^50 := by
  rw [freeMass,meshMass,add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d i =>
    free_layer_close o g p h (mem_Icc.mp i).1 (mem_Icc.mp i).2).trans ?_)
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 10^50),
    exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),one_mul]
  have e : ((Icc 2 (2*10^70:ℕ)).card:ℝ) ≤ 2*10^70 := by
    exact_mod_cast (show (Icc 2 (2*10^70:ℕ)).card ≤ 2*10^70 by rw [Nat.card_Icc];omega)
  linarith only [e,add_one_le_exp ((10:ℝ)^196)]

theorem mesh_compare (p : 0 < j) {R B : ℝ} (u : ∀ᶠ m in atTop, |freeMass o j m-R| ≤ B) :
    |o.meshMain g j-R| ≤ 1/10^50 + B := by
  apply le_of_tendsto ((mesh_limit o g j).sub tendsto_const_nhds).abs
  filter_upwards [u,eventually_gt_atTop 0] with m b h
  exact (abs_sub_le _ (freeMass o j m) _).trans
    (add_le_add (by rw [abs_sub_comm];exact free_close_total o g p h) b)

theorem from_free (p : 0 < j)
    (a : ∀ i, ∀ᶠ m in atTop, |freeMass (.one i) j m-main i| ≤ 1/10^14)
    (b : ∀ i r, ∀ᶠ m in atTop, |freeMass (.two i r) j m-entry i r| ≤ 16/10^8) :
    meshFirst g j ∧ meshSecond g j :=
  ⟨fun i => (mesh_compare _ g p (a i)).trans (by norm_num),
   fun i r => (mesh_compare _ g p (b i r)).trans (by norm_num)⟩
end
end Explicit.Lattice
