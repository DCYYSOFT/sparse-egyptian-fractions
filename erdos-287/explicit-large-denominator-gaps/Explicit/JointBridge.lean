import Explicit.AgreeLayer
namespace Explicit.Lattice.Rays
open Finset Mark Filter Topology
noncomputable section
variable {j : ℕ}

theorem fine_eventually : ∀ᶠ m in atTop, Fine m := by
  filter_upwards [eventually_gt_atTop 0,(Tendsto.const_mul_atTop eps_pos
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with m p u
  exact ⟨p,u⟩

theorem agrees_limit {f g : ℕ → Stat} (e : agrees f g) {δ : ℝ} (t : 0 < δ) :
    ∀ᶠ m in atTop, |m*expect m (restrict m (f m))-m*expect m (restrict m (g m))| ≤ δ := by
  choose K h using layer_bound e
  let S := range (2*10^70+1)
  have a : Tendsto (fun m : ℕ => (∑ d ∈ S,K d)/m) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (∑ d ∈ S,K d)
  filter_upwards [eventually_gt_atTop 0,a.eventually (ge_mem_nhds t)] with m q u
  rw [layer_sum q,layer_sum q,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => h d m q).trans ?_)
  rw [← sum_div]
  exact u

def mean (i k : Entry) (j m : ℕ) := m*expect m (joint i k j m)

theorem joint_bridge (p : 0 < j) (i k : Entry) :
    ∀ᶠ m in atTop, |freeMass (.two i k) j m-mean i k j m| ≤ 1/10^14 := by
  let f : ℕ → Stat := fun m d y => raw i j m d y*raw k j m d y
  have e : agrees f (joint i k j) := (agrees_row p i).mul (agrees_row p k)
  filter_upwards [fine_eventually,agrees_limit e (by norm_num : (0:ℝ) < 1/10^15)] with m q h
  have z : (fun _ => free (.two i k) j m : Stat) = restrict m (f m) := by
    funext d y
    simp only [free,restrict,f,raw_eq,Observable.eval]
  rw [free_identity p q.pos,z,mean]
  exact (abs_sub_le _ _ _).trans ((add_le_add h (joint_loss p q i k)).trans (by norm_num))

theorem mesh_second_of_mean (p : 0 < j) (g : Products.Mesh)
    (h : ∀ i k, ∀ᶠ m in atTop, |mean i k j m-entry i k| ≤ 15/10^8) : meshSecond g j := by
  intro i k
  have t : ∀ᶠ m in atTop, |freeMass (.two i k) j m-entry i k| ≤ 16/10^8 := by
    filter_upwards [joint_bridge p i k,h i k] with m u v
    exact (abs_sub_le _ _ _).trans ((add_le_add u v).trans (by norm_num))
  exact (mesh_compare _ g p t).trans (by norm_num)
end
end Explicit.Lattice.Rays
