import Explicit.Modulus
import Explicit.Geometry
namespace Explicit.Sieve
open Explicit.Geometry
noncomputable section
def K (H : ℕ) := H^(54*H)
def low (H : ℕ) (x : Vertex) := ⌊(z x - 0.0000001)*K H⌋₊
def high (H : ℕ) (x : Vertex) := ⌊(z x + 0.0000001)*K H⌋₊

theorem K_space {H : ℕ} (h : 10000 ≤ H) :
    10000000 * (H:ℝ)^(52*H) * V H ≤ (K H:ℝ) := by
  have v := V_bound h
  have m : 10000000 ≤ H^H := (show 10000000 ≤ 10000^2 by decide).trans
    ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have t := Nat.mul_le_mul (Nat.mul_le_mul_right (H^(52*H)) m) v
  rw [← pow_add,← pow_add,show H + 52*H + H = 54*H by omega] at t
  exact_mod_cast t

theorem K_lower {H : ℕ} (h : 10000 ≤ H) : 10000000 ≤ (K H:ℝ) := by
  have m : 10000000 ≤ K H := (show 10000000 ≤ 10000^2 by decide).trans
    ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact_mod_cast m

theorem length {H : ℕ} (h : 10000 ≤ H) (x : Vertex) :
    low H x ≤ high H x ∧ (H:ℝ)^(52*H) ≤ ((high H x:ℝ)-low H x)/V H := by
  have k := K_lower h
  have p : (0:ℝ) ≤ (z x-0.0000001)*K H := mul_nonneg (by linarith [(z_bounds x).1]) (by positivity)
  have r : (0:ℝ) < V H := by exact_mod_cast V_pos H
  unfold low high
  constructor
  · apply Nat.floor_mono
    linarith
  · rw [le_div_iff₀ r]
    linarith [Nat.floor_le p,Nat.lt_floor_add_one ((z x + 0.0000001)*K H),K_space h]

theorem box_spec {H n : ℕ} (h : 10000 ≤ H) (x : Vertex) (m : n ∈ Finset.Ioc (low H x) (high H x)) :
    near x ((n:ℝ)/K H) ∧ residue x ≤ n ∧ n ≤ 2*K H := by
  have k := K_lower h
  have pk : (0:ℝ) < K H := by linarith
  have b := (z_bounds x).1
  have p : (0:ℝ) ≤ (z x-0.0000001)*K H := mul_nonneg (by linarith) pk.le
  have a := (Nat.floor_lt p).mp (Finset.mem_Ioc.mp m).1
  have c := (Nat.le_floor_iff (show (0:ℝ) ≤ (z x+0.0000001)*K H from
    mul_nonneg (by linarith) pk.le)).mp (Finset.mem_Ioc.mp m).2
  have t : near x ((n:ℝ)/K H) := by
    rw [near,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pk,div_le_iff₀ pk]
    constructor <;> linarith
  have q : (12:ℝ) ≤ n := by nlinarith
  exact ⟨t,(residue_range _).2.trans (by exact_mod_cast q),
    by exact_mod_cast (div_le_iff₀ pk).mp (near_bounds t).2⟩
end
end Explicit.Sieve
