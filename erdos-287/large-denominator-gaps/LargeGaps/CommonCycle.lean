import LargeGaps.Response
namespace LargeGaps.Design
open Finset Lines Route
open scoped SchwartzMap Classical
noncomputable section
variable {h m g N T : ℕ} {L : Lines (Fin h)} {a b δ r : ℝ}
  (D : Design L a b δ) (e : Order h 2) (v : ShortWeight m g r)

def common (N P T : ℕ) :=
  modulus D.w * blanket (cutoff D.w (N^2)) * Nat.factorial (P^2) * Nat.factorial (P^2) ∣ T

theorem common_exists (N P X : ℕ) : ∃ T, X < T ∧ D.common N P T := by
  let t := modulus D.w * blanket (cutoff D.w (N^2)) * Nat.factorial (P^2) * Nat.factorial (P^2)
  have tp : 0 < t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (modulus_pos _) (blanket_pos _))
    (Nat.factorial_pos _)) (Nat.factorial_pos _)
  exact ⟨t*(X+1),Nat.le_mul_of_pos_left _ tp,dvd_mul_right _ _⟩

theorem common_path {P : ℕ} (q : D.common N P T) (f : D.Paths N)
    (m : ℕ) (hm : m ∈ (D.route e).routes f P) (d : ℕ) (hd : d ∈ Icc 1 (P^2)) :
    pathMod f*m*d ∣ T := by
  obtain ⟨mp,mu⟩ := mem_Icc.mp (mem_filter.mp hm).1
  obtain ⟨dp,du⟩ := mem_Icc.mp hd
  exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (joint_in_blanket _ f)) (Nat.dvd_factorial mp mu))
    (Nat.dvd_factorial dp du)) q

def smoothMain (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) : ℂ :=
  ↑((N:ℝ)/modulus D.w * signedMean false (cutoff D.w (N^2))
    (D.augment e v.v) (Real.log N)⁻¹) * ∫ x : ℝ, ψ x

theorem response_main (ψ : 𝓢(ℝ,ℂ)) (hn : 1 < N) (hr : r < 3/11)
    (tp : 0 < T) {P : ℕ} (q : D.common N P T) :
    D.smoothMain e v ψ N =
    ∑ f : D.Paths N, (D.mass N f : ℂ) *
      ∑ n ∈ Ioc 0 T, D.response e v N f n * ((N:ℂ)/T * ∫ x : ℝ, ψ x) := by
  have per : modulus D.w * blanket (cutoff D.w (N^2)) ∣ T :=
    dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) q
  have u := D.aug_narrow e v.v v.cut
  have room : δ+(↑(2:ℕ):ℝ)*r ≤ 2 := by push_cast; linarith [D.upper]
  rw [← D.response_sum e v hn T (fun _ => (N:ℂ)/T * ∫ x : ℝ, ψ x),← sum_mul,
    ← Complex.ofReal_sum,D.screen.cycle_mean hn room u per,smoothMain]
  push_cast
  have t : (T:ℂ) ≠ 0 := by exact_mod_cast tp.ne'
  field_simp
end
end LargeGaps.Design
