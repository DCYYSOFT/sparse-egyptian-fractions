import LargeGaps.Ramp
namespace LargeGaps
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
noncomputable section
variable {s r : ℝ}

def auxLine (h : s < r) : SmoothLine where
  f x := smoothTransition (x+2) * (ramp s r x/ramp s r 0)
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := r))
    intro x hx
    change smoothTransition (x+2) * (ramp s r x/ramp s r 0) ≠ 0 at hx
    constructor
    · exact le_of_not_gt fun ht => hx (by rw [smoothTransition.zero_of_nonpos (by linarith),zero_mul])
    · exact le_of_not_gt fun ht => hx (by rw [ramp_zero h ht.le,zero_div,mul_zero])
  smooth := (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x+2))).mul
    ((ramp_smooth s r).div_const _)

theorem aux_eq (h : s < r) {x : ℝ} (hx : -1 ≤ x) :
    (auxLine h).f x = ramp s r x/ramp s r 0 := by
  change smoothTransition (x+2) * _ = _
  rw [smoothTransition.one_of_one_le (by linarith),one_mul]

theorem aux_at_zero (hs : 0 < s) (h : s < r) : (auxLine h).f 0 = 1 := by
  rw [aux_eq h (by norm_num),div_self (hs.trans_le (ramp_mass hs h)).ne']

theorem aux_range (hs : 0 < s) (h : s < r) {x : ℝ} (hx : 0 ≤ x) :
    (auxLine h).f x ∈ Icc (0:ℝ) 1 := by
  have m := hs.trans_le (ramp_mass hs h)
  rw [aux_eq h (by linarith)]
  exact ⟨div_nonneg (ramp_range h hx).1 m.le,(div_le_one m).mpr (ramp_range h hx).2⟩

theorem aux_cut (hs : 0 < s) (h : s < r) {x : ℝ} (hx : r ≤ x) :
    (auxLine h).f x = 0 := by
  rw [aux_eq h (by linarith),ramp_zero h hx,zero_div]

theorem aux_deriv (h : s < r) {x : ℝ} (hx : 0 ≤ x) :
    deriv (auxLine h).f x = -flat s r x/ramp s r 0 := by
  have e : (auxLine h).f =ᶠ[𝓝 x] (fun y => ramp s r y/ramp s r 0) := by
    filter_upwards [lt_mem_nhds (by linarith : -1 < x)] with y hy
    exact aux_eq h (le_of_lt hy)
  exact e.deriv_eq.trans ((ramp_deriv s r x).div_const _).deriv

theorem aux_energy (hs : 0 < s) (h : s < r) : lineEnergy (auxLine h) ≤ 1/s := by
  have hr := hs.trans h
  have m := hs.trans_le (ramp_mass hs h)
  have d : ∀ x ∈ Ioi (0:ℝ) \ Ioc 0 r, deriv (auxLine h).f x ^ 2 = 0 := by
    intro x hx
    have p : 0 < x := hx.1
    have b : r ≤ x := le_of_not_ge fun u => hx.2 ⟨p,u⟩
    rw [aux_deriv h p.le,flat_right h b]
    simp
  rw [lineEnergy,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self d]
  have c := (flat_smooth s r).continuous
  have u : IntegrableOn (flat s r) (Ioc 0 r) := (c.intervalIntegrable 0 r).1
  apply le_trans (b := ∫ x in Ioc (0:ℝ) r, flat s r x/(ramp s r 0)^2)
  · apply setIntegral_mono_on ((energy_integrable _).mono_set Ioc_subset_Ioi_self)
      (u.div_const _) measurableSet_Ioc
    intro x hx
    rw [aux_deriv h hx.1.le,div_pow,neg_sq]
    have z := flat_range s r x
    exact div_le_div_of_nonneg_right (by nlinarith [z.1,z.2]) (sq_nonneg _)
  · have e : (∫ x in Ioc (0:ℝ) r, flat s r x) = ramp s r 0 := by
      rw [← intervalIntegral.integral_of_le hr.le,ramp,intervalIntegral.integral_symm]
    rw [integral_div,e]
    exact le_trans (le_of_eq (show ramp s r 0 / ramp s r 0 ^ 2 = 1/ramp s r 0 by field_simp))
      (one_div_le_one_div_of_le hs (ramp_mass hs h))
structure ShortWeight (m g : ℕ) (r : ℝ) where
  v : SmoothLine
  start : v.f 0 = 1
  range : ∀ x, 0 ≤ x → v.f x ∈ Icc (0:ℝ) 1
  cut : ∀ x, r ≤ x → v.f x = 0
  pos : 0 < lineEnergy v
  budget : lineEnergy v * m < g

theorem short_weight {m g : ℕ} (hm : 0 < m) (hr : 0 < r) (hg : 1/r*m < g) :
    Nonempty (ShortWeight m g r) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have gp := lt_trans (by positivity : 0 < 1/r*m) hg
  have q : (m:ℝ)/g < r := by
    rw [one_div,inv_mul_lt_iff₀ hr] at hg
    exact (div_lt_iff₀ gp).mpr hg
  obtain ⟨s,hs,h⟩ := exists_between q
  have sp := (div_pos mp gp).trans hs
  refine ⟨⟨auxLine h,aux_at_zero sp h,fun _ hx => aux_range sp h hx,
    fun _ hx => aux_cut sp h hx,energy_pos _ hr ?_,?_⟩⟩
  · rw [aux_cut sp h le_rfl,aux_at_zero sp h]
    exact zero_ne_one
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (aux_energy sp h) mp.le)
    rw [one_div,inv_mul_lt_iff₀ sp]
    exact (div_lt_iff₀ gp).mp hs
end
end LargeGaps
