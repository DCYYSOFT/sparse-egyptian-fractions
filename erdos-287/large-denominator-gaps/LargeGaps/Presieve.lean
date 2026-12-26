import LargeGaps.FullEuler
namespace LargeGaps
open Filter Finset
open scoped Topology
noncomputable section

def unitDensity (w : ℕ) : ℝ := ∏ p ∈ below w, (1-1/(p.val:ℝ))

theorem unitDensity_pos (w : ℕ) : 0 < unitDensity w := by
  apply prod_pos
  intro p _
  have h : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)

theorem basic_limit (x y : ℂ) (p : Nat.Primes) :
    Tendsto (fun t => basicFactor x y t p) (𝓝[>] (0:ℝ))
      (𝓝 ((1-1/(p.val:ℝ):ℝ):ℂ)) := by
  let a : ℂ := ((1/(p.val:ℝ):ℝ):ℂ)
  have h : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have nz : 1-a ≠ 0 := by
    unfold a
    exact_mod_cast (sub_pos.mpr ((div_lt_one (by linarith : 0 < (p.val:ℝ))).mpr h)).ne'
  have u := pWave_limit p.property.pos x
  have v := pWave_limit p.property.pos y
  have q := ((tendsto_const_nhds (x := (1:ℂ))).sub (u.const_mul a)).mul
    ((tendsto_const_nhds (x := (1:ℂ))).sub (v.const_mul a))
  have d := (tendsto_const_nhds (x := (1:ℂ))).sub ((u.mul v).const_mul a)
  have e := q.div d (by simpa only [mul_one] using nz)
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  simp only [mul_one,mul_div_cancel_right₀ _ nz] at e
  exact e

theorem divided_limit (w : ℕ) {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Tendsto (dividedPair w x y) (𝓝[>] (0:ℝ)) (𝓝 ((x*y/(x+y))/unitDensity w)) := by
  have nz {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun hz => by simp [hz] at h
  have z := pair_limit (nz hx) (nz hy) (nz (by rw [Complex.add_re]; positivity))
  have d : Tendsto (fun t => ∏ p ∈ below w, basicFactor x y t p)
      (𝓝[>] (0:ℝ)) (𝓝 (unitDensity w:ℂ)) := by
    rw [unitDensity,Complex.ofReal_prod]
    exact tendsto_finsetProd _ (fun i _ => basic_limit x y i)
  exact z.div d (Complex.ofReal_ne_zero.mpr (unitDensity_pos w).ne')
end
end LargeGaps
