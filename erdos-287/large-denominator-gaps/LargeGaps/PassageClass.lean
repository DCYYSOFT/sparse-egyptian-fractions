import LargeGaps.LastRoot
import LargeGaps.Config
namespace LargeGaps.Route
open Finset Lines
open scoped Classical
noncomputable section
variable {ι κ : Type*} {L : Lines ι} {w c P m : ℕ} {S : Finset (Above w)}
  (D : Route L κ w c) (f : S → Pick κ)

def feasible (m : ℕ) := ∃ n, D.pass f n ∧ m ∣ L.eval n D.j

def routes (P : ℕ) := (Icc 1 (P^2)).filter (D.feasible f)
def residue (m : ℕ) := if h : D.feasible f m then h.choose else 0

def flag (n m d : ℕ) : ℂ :=
  if (D.pass f n ∧ m ∣ L.eval n D.j) ∧ d ∣ L.eval n D.i then 1 else 0

theorem route_residue (hm : m ∈ D.routes f P) :
    D.pass f (D.residue f m) ∧ m ∣ L.eval (D.residue f m) D.j := by
  have h := (mem_filter.mp hm).2
  rw [residue,dite_eq_left h]
  exact h.choose_spec

theorem residue_unit (hm : m ∈ D.routes f P) :
    (L.A D.i*D.residue f m + L.B D.i).Coprime (L.A D.i*(pathMod f*m)) := by
  obtain ⟨h,d⟩ := D.route_residue f hm
  rw [← mul_assoc]
  exact (D.pass_both f h d).2

theorem route_unit (hm : m ∈ D.routes f P) :
    IsUnit ((L.A D.i : ZMod (L.A D.i*pathMod f*m))*(D.residue f m:ℤ)+(L.B D.i:ℤ)) := by
  push_cast
  rw [← Nat.cast_mul,← Nat.cast_add,ZMod.isUnit_iff_coprime,mul_assoc]
  exact D.residue_unit f hm

theorem flag_on (hm : m ∈ D.routes f P) (d n : ℕ) :
    D.flag f n m d = if n ≡ D.residue f m [MOD pathMod f*m] ∧ d ∣ L.A D.i*n+L.B D.i
      then 1 else 0 := by
  obtain ⟨h,k⟩ := D.route_residue f hm
  simp only [flag,D.pass_pair_iff f h k]
  rfl

theorem flag_off (hm : m ∈ Icc 1 (P^2)) (no : m ∉ D.routes f P) (d n : ℕ) :
    D.flag f n m d = 0 := by
  exact ite_eq_right (fun h => no (mem_filter.mpr ⟨hm,n,h.1⟩))

theorem path_pos : 0 < pathMod f := Nat.mul_pos (modulus_pos w) (joint_pos (underlying_prime S) f)
end
end LargeGaps.Route
