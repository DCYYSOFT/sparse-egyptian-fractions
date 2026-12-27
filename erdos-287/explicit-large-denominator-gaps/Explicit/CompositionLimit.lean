import Explicit.Composition
namespace Explicit.Lattice
open Real Finset Products Filter Topology Mark
noncomputable section
variable (o : Observable) (g : Mesh) (j : ℕ)

theorem part_limit (ws : List Segment) (h : 2 ≤ ws.length) :
    Tendsto (fun m => part m ws m) atTop (𝓝 (volumeAt ws)) := by
  obtain ⟨ts,w,v,rfl⟩ := Mesh.last_pair ws h
  rw [volume_last]
  have t := slice_limit v (ts ++ [w]) (t := 0) tendsto_const_nhds (by simp)
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m p
  have e := slice_part v p (ts ++ [w]) (le_refl m)
  rw [div_self (Nat.cast_pos.mpr p : (0:ℝ) < m).ne',sub_self,List.append_assoc] at e
  exact e

def boxMass (m d : ℕ) :=
  (∑ x : Fin d → g.cells, boxValue g j o.eval x * part m (g.segments x) m) / d.factorial

def meshMass (m : ℕ) :=
  o.eval primeValue + ∑ d ∈ Icc 2 (2*10^70), boxMass o g j m d

theorem mass_limit (d : ℕ) (h : 2 ≤ d) :
    Tendsto (fun m => boxMass o g j m d) atTop (𝓝 (o.layerVolume g j d)) := by
  unfold boxMass Observable.layerVolume
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro x _
  exact tendsto_const_nhds.mul (part_limit _ (by simp [Mesh.segments,h]))

theorem mesh_limit :
    Tendsto (meshMass o g j) atTop (𝓝 (o.meshMain g j)) := by
  unfold meshMass Observable.meshMain Observable.totalVolume
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun d i =>
    mass_limit o g j d (mem_Icc.mp i).1)
end
end Explicit.Lattice
