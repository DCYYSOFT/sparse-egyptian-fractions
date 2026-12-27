import Explicit.Ramp
namespace Explicit.Mark
noncomputable section
def endpoint : Fin 27 → ℕ := ![2450,2500,2550,2600,2650,2715,2800,2900,3000,
  3100,3200,3300,3400,3500,3600,3700,3800,3900,4000,4100,4200,4300,4400,4500,4600,4700,4760]
def lo (i : Entry) := endpoint ⟨i.val-5,by omega⟩
def hi (i : Entry) := endpoint ⟨i.val-4,by omega⟩
def first (i : Entry) :=
  if i.val < 2 then 271437000 else if i.val = 2 then 225014750 else
  if i.val = 3 then 248225875 else if i.val = 4 then 486451750 else 486450000-hi i*100000
def second (i : Entry) :=
  if i.val = 0 then 271437000 else if i.val < 3 then 225014750 else
  if i.val = 3 then 248225875 else 10000000
def s (i : Entry) := (first i:ℝ)/10^9
def z (i : Entry) := (second i:ℝ)/10^9
def lower (i : Entry) := (lo i:ℝ)/10000
def upper (i : Entry) := (hi i:ℝ)/10000

theorem intervals : ∀ i : Entry, 10000000 ≤ second i ∧ second i ≤ first i ∧
    first i ≤ 486451750 ∧ hi i ≤ 4760 ∧ (5 ≤ i.val → 2450 ≤ lo i ∧ lo i < hi i ∧
    first i + second i + hi i*100000 = 496450000 ∧ first i < lo i * 100000) := by
  decide +kernel

theorem supported (i : Entry) : eps < z i ∧ z i ≤ s i ∧ s i < 1/2 ∧ upper i < 1/2 := by
  obtain ⟨a,b,c,d,_⟩ := intervals i
  have u : (10000000:ℝ) ≤ second i := by exact_mod_cast a
  have v : (second i:ℝ) ≤ first i := by exact_mod_cast b
  have w : (first i:ℝ) ≤ 486451750 := by exact_mod_cast c
  have t : (hi i:ℝ) ≤ 4760 := by exact_mod_cast d
  unfold eps s z upper
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩
end
end Explicit.Mark
