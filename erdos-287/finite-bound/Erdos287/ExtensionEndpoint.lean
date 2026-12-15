import Erdos287.ExtensionRow

/- Evaluate the requested floor exactly. The exponential is evaluated at
   half its argument and then squared, so Real.exp_bound' applies directly. -/
namespace Erdos287.R72
open Finset Erdos287.R9

set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 0

/-- Numerator and denominator of the Taylor sum at a/b through degree n. -/
def taylor (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let z := taylor a b n
    ((n+1)*b*z.1 + a^(n+1), (n+1)*b*z.2)

theorem taylor_den (a b n : ℕ) :
    (taylor a b n).2 = n.factorial * b^n := by
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    simp only [taylor, ih, Nat.factorial_succ, pow_succ]
    ring

theorem taylor_eq (a b n : ℕ) (hb : 0 < b) :
    ∑ k ∈ range (n+1), ((a : ℝ) / b)^k / k.factorial =
    ((taylor a b n).1 : ℝ) / (taylor a b n).2 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    rw [sum_range_succ, ih, taylor_den, taylor_den]
    simp only [taylor, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_one, div_pow, pow_succ]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp

def tailNum (a b n : ℕ) := (n+1)*b*(taylor a b n).1 + 2*a^(n+1)

/-- Two times the first omitted term bounds the tail. -/
theorem taylor_bounds (a b n : ℕ) (hb : 0 < b) (hab : a ≤ b) :
    ((taylor a b n).1 : ℝ) / (taylor a b n).2 ≤ Real.exp (a/(b : ℝ)) ∧
    Real.exp (a/(b : ℝ)) ≤ (tailNum a b n : ℝ) / (taylor a b (n+1)).2 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hlo : (0 : ℝ) ≤ a/(b : ℝ) := by positivity
  have hhi : (a : ℝ)/b ≤ 1 := (div_le_one hbr).mpr (by exact_mod_cast hab)
  constructor
  · rw [← taylor_eq a b n hb]
    exact Real.sum_le_exp_of_nonneg hlo _
  · have h := Real.exp_bound' (x := a/(b : ℝ)) hlo hhi (n := n+1) (by omega)
    rw [taylor_eq a b n hb] at h
    have ht {x f z : ℝ} (hx : 0 ≤ x) (hf : 0 < f) (hz : 1 ≤ z) :
        x * (z+1) / (f*z) ≤ 2*(x/f) := by
      have hz' : 0 < z := by linarith
      field_simp
      nlinarith
    apply h.trans
    refine (add_le_add (le_refl _) (ht (by positivity) (by positivity) ?_)).trans ?_
    · norm_cast; omega
    · rw [taylor_den, taylor_den]
      simp only [tailNum, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_one, Nat.cast_ofNat, div_pow, pow_succ]
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp
  
theorem floor_sq (t a b : ℕ) :
    ⌊(t : ℝ) * ((a : ℝ)/b)^2⌋₊ = t*a^2/b^2 := by
  rw [div_pow, ← mul_div_assoc, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.floor_div_eq_div]

def value : ℕ :=
  T * (taylor 40157 80000 480).1^2 / (taylor 40157 80000 480).2^2

def ceilingTest : ℕ :=
  T * (tailNum 40157 80000 480)^2 / (taylor 40157 80000 481).2^2

theorem bracket_eq : value = ceilingTest := by decide +kernel

theorem extension_eq :
    value = ⌊2 * (116946569 : ℝ)^127 * Real.exp (40157/40000)⌋₊ := by
  have hx : 2 * (116946569 : ℝ)^127 * Real.exp (40157/40000) =
      (T : ℝ) * Real.exp ((40157 : ℕ) / (80000 : ℕ) : ℝ)^2 := by
    have step : (40157/40000 : ℝ) =
        ((40157 : ℕ) / (80000 : ℕ) : ℝ) + ((40157 : ℕ) / (80000 : ℕ) : ℝ) := by norm_num
    rw [step, Real.exp_add, sq]
    change _ = ((2 * 116946569^127 : ℕ) : ℝ) * _
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hx]
  obtain ⟨bl,bu⟩ := taylor_bounds 40157 80000 480 (by decide) (by decide)
  have hl := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) bl 2) (Nat.cast_nonneg T))
  have hu := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le bu 2) (Nat.cast_nonneg T))
  rw [floor_sq] at hl hu
  exact Nat.le_antisymm hl (hu.trans_eq bracket_eq.symm)

theorem endpoint_order : W ≤ endpoint ∧ endpoint < value ∧ value ≤ 2*W := by
  decide +kernel

/-- The decimal integer in the paper log, tested in the kernel. -/
theorem value_decimal : value =
    235201273180245493001502206221343647976146409366904747756094642308323183115140287528771497986468896173637865948548240849759210638980455339454211328540361342574227197087678192184081956474311955993192229883301396305536772180103546900259538440963709127405903796639988101684686316954831201367783548332201884173722128007054423879654592779773694449166337555031056347806891365774885299683413833210600087446923417440416612984184386407931765165191816887668778485989693923729082224603320088191989648238925890973118185300206660676151644250844651879966528029750576095032549946578040711119921583797697104188378101386389778531024489932795164803042480420134280863070343889564006972146667988618642644011915659927561330141283119537093876979155445356224836643718535591956116609486005569387420647202986046306352490228255200494534672963299603626672451651017080014776598660550481053025938308738257017526117485066247638075809031673922598376301169053559020820585649769345355190881309788367489435692124944849166828933524009107576255436762935790495491 := by decide +kernel

#print axioms bracket_eq
#print axioms extension_eq
#print axioms endpoint_order
#print axioms value_decimal
end Erdos287.R72
