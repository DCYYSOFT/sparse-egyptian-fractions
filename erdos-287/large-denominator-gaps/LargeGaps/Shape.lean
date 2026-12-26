import LargeGaps.BinScale
namespace LargeGaps
open Finset Filter
open scoped Topology
noncomputable section

def fullI (δ : ℝ) (h : ℕ) := primary h (scaleCount h) (spacing δ h) (reach h)
def oneJ (δ : ℝ) (h : ℕ) := sliced (h-1) 1 (scaleCount h) (spacing δ h) (reach h)
def twoK (δ : ℝ) (h : ℕ) := sliced (h-2) 2 (scaleCount h) (spacing δ h) (reach h)
def perIndex (δ : ℝ) (h : ℕ) := unitEnergy (spacing δ h) (scaleCount h)
def betaWeight (δ : ℝ) (h : ℕ) := oneJ δ h / fullI δ h
def correlation (δ : ℝ) (h : ℕ) := twoK δ h * fullI δ h / (oneJ δ h)^2

variable {δ : ℝ} {h : ℕ}

structure Shape (δ : ℝ) (h : ℕ) : Prop where
  dpos : 0 < perIndex δ h
  ipos : 0 < fullI δ h
  jpos : 0 < oneJ δ h
  il : (1-loss h)*perIndex δ h ^ h ≤ fullI δ h
  iu : fullI δ h ≤ perIndex δ h ^ h
  jl : (1-loss h)*(scaleCount h:ℝ)^2 * perIndex δ h ^ (h-1) ≤ oneJ δ h
  ku : twoK δ h ≤ ((scaleCount h:ℝ)^2)^2 * perIndex δ h ^ (h-2)

theorem shape (hd : 0 < δ) (hp : 0 < h) (hl : 0 < depth h) : Shape δ h := by
  have a := spacing_pos hd hp hl
  have t := reach_pos hp hl
  have j : 0 < scaleCount h := pow_pos hl _
  have p : 0 < perIndex δ h := unit_pos a j
  have e : 0 < 1-loss h := by linarith [loss_half hl]
  have il : (1-loss h)*perIndex δ h ^ h ≤ fullI δ h :=
    primary_lower a j t ((mass_room hl le_rfl).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by unfold loss; positivity)))
  have jl : (1-loss h)*(scaleCount h:ℝ)^2 * perIndex δ h ^ (h-1) ≤ oneJ δ h := by
    simpa only [Nat.cast_one,pow_one,oneJ,perIndex] using
      sliced_lower (n := h-1) (d := 1) a j t
        (by simpa using completion_room hp hl) (mass_room hl (Nat.sub_le h 1))
  exact ⟨p,lt_of_lt_of_le (by positivity) il,lt_of_lt_of_le (by positivity) jl,
    il,primary_upper _ _ a _,jl,sliced_upper _ _ _ a _⟩

theorem beta_lower (hp : 0 < h) (hl : 0 < depth h) (s : Shape δ h) :
    (scaleCount h:ℝ)^2/(2*perIndex δ h) ≤ betaWeight δ h := by
  have p := s.dpos
  have i := s.ipos
  rw [betaWeight,div_le_div_iff₀ (by positivity) i]
  apply (mul_le_mul_of_nonneg_left s.iu (sq_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right s.jl (by positivity))
  have u := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-loss h by linarith [loss_half hl])
    (show 0 ≤ (scaleCount h:ℝ)^2 * perIndex δ h ^ (h-1) * (2*perIndex δ h) by positivity)
  have eq : perIndex δ h ^ h = perIndex δ h ^ (h-1) * perIndex δ h := by
    rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [eq]
  linarith

theorem correlation_upper (hp : 2 ≤ h) (hl : 0 < depth h) (s : Shape δ h) :
    correlation δ h ≤ 1/(1-loss h)^2 := by
  have p := s.dpos
  have i := s.ipos
  have j := s.jpos
  have e : 0 < 1-loss h := by linarith [loss_half hl]
  rw [correlation,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul s.ku s.iu i.le (by positivity))
    (sq_nonneg _)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) s.jl 2)
  have eq : perIndex δ h ^ (h-2) * perIndex δ h ^ h = (perIndex δ h ^ (h-1))^2 := by
    rw [← pow_add,← pow_mul,show h-2+h=(h-1)*2 by omega]
  exact le_of_eq (by rw [mul_assoc _ (perIndex δ h ^ (h-2)),eq]; ring)
end
end LargeGaps
