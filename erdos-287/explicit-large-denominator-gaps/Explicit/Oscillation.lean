import Explicit.DivisorCap
import LargeGaps.Controlled
namespace Explicit.Oscillation
open Filter Finset LargeGaps

noncomputable def tinyPower : ℝ := 1/10^8

theorem smooth_trilinear {H J : ℕ} (a : 10000 ≤ H) (b : 1940400 ≤ Real.log H)
    (m : onset H ≤ J) :
    let N := scale J
    let k : ℕ := 4
    let η := tinyPower
    ∀ (M L X Y : Finset ℕ) (Q : ℕ) (B : ℝ) (z : ℕ → ℂ),
    bounded L (N^k) → bounded X (N^k) → bounded Y (N^k) →
    (∀ m ∈ M, LargeGaps.Controlled m Q L X Y B (z m)) →
    (∑ m ∈ M, ‖z m‖)^4 ≤
      (M.card:ℝ)^2 * (((2*B)^4 * (((L.card*X.card:ℕ):ℝ)^2 * Q)) *
        (((((M.card*(L.card*X.card)+(L.card*X.card)^2):ℕ):ℝ) * (N:ℝ)^η) *
         ((((M.card*Y.card^2+Y.card^4):ℕ):ℝ) * (N:ℝ)^η))) := by
  intro N k η
  have n : 2 ≤ N := by unfold N;have := (onset_room a m).1;omega
  let T := ⌊(N:ℝ)^η⌋₊
  have tp : (T:ℝ) ≤ (N:ℝ)^η := Nat.floor_le (by positivity)
  have hT (i : ℕ) (e : i ≤ N^(2+k*4)) : i.divisors.card ≤ T :=
    Nat.le_floor (((divisor_cap a b m (e.trans (Nat.pow_le_pow_right
      (by omega : 1 ≤ N) (by decide : 2+4*4 ≤ 20))))).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [η,tinyPower])))
  intro M L X Y Q B z l x y h
  have top : 4*(N^k)^4 ≤ N^(2+k*4) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (show 2^2 ≤ N^2 from Nat.pow_le_pow_left n 2)
  obtain ⟨u,v⟩ := counts (one_le_pow₀ (by omega : 1 ≤ N) : 1 ≤ N^k)
    (fun i e => hT i (e.trans top)) M L X Y l x y
  apply (LargeGaps.average M (fun i => ‖z i‖) (fun i => products L X i) (fun i => energy Y i)
    ((2*B)^4 * (((L.card*X.card:ℕ):ℝ)^2 * Q)) (by positivity) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun m hm => (h m hm).fourth)).trans
  rw [← Nat.cast_sum,← Nat.cast_sum]
  have a1 := Nat.cast_le (α := ℝ) |>.mpr u
  have a2 := Nat.cast_le (α := ℝ) |>.mpr v
  rw [Nat.cast_mul] at a1 a2
  gcongr
  · exact a1.trans (by gcongr)
  · exact a2.trans (by gcongr)
end Explicit.Oscillation
