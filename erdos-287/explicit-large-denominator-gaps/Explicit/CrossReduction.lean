import Explicit.PartitionChecks
import Explicit.MeshReduction
namespace Explicit
open Geometry Distribution Products Mark
noncomputable section

theorem Lattice.Rays.Cert.mixed_complete : Lattice.Rays.mixed_check := by
  intro i k a b
  let u : Fin 26 := ⟨i.val-5,by omega⟩
  let v : Fin 5 := ⟨k.val,b⟩
  have e : (⟨u.val+5,by omega⟩ : Entry) = i := by
    apply Fin.ext
    simp only [u]
    omega
  have t := Lattice.Rays.Cert.checked u v
  rw [e] at t
  exact Lattice.Rays.Cert.passes_sound a t

theorem Lattice.mesh_second (g : Mesh) {j : ℕ} (p : 0 < j) : meshSecond g j :=
  Lattice.Rays.second_reduced Lattice.Rays.Cert.mixed_complete p g

theorem cross_reduction
    (cross : ∀ {M p : ℕ} (m : M₀ ≤ M), Clear (scale M) p →
      ∀ D : Design labels dimension p, Cross (D.actual dim_log m)) : Goal := by
  obtain ⟨g⟩ := mesh_exists
  have v : 0 < 1000*dimension := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) dim_ten)
  exact mesh_reduction g (Lattice.mesh_first g v) (Lattice.mesh_second g v) cross
end
end Explicit
