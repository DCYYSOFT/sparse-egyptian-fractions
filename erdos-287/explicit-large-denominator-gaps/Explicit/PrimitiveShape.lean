import Explicit.KernelSquare
namespace Explicit.Distribution
open DirichletCharacter
variable {q p : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem primitive_odd (u : χ.IsPrimitive) (v : χ^2 = 1) (h : p.Prime) (a : p ≠ 2) :
    ¬ p^2 ∣ q := by
  rintro ⟨k,b⟩
  have w : q = p*(p*k) := by rw [b];ring
  have d : 0 < p*k := Nat.pos_of_mul_pos_left (w ▸ NeZero.pos q : 0 < p*(p*k))
  have e : p*k < q := w.symm ▸ (lt_mul_of_one_lt_left d h.one_lt)
  obtain ⟨t,m⟩ := h.odd_of_ne_two a
  have z : (p:ZMod q) * (p*k) = 0 := by
    exact_mod_cast (show (↑(p*(p*k)):ZMod q) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_of_eq w))
  apply no_kernel_square u v (show p*k ∣ q by rw [w];exact dvd_mul_left _ _) e
    (((t:ZMod q)+1)*(p*k))
  · have j : (p:ZMod q) = 2*t+1 := by rw [m];push_cast;rfl
    rw [Nat.cast_mul]
    linear_combination z - ((p:ZMod q)*k)*j
  · have g : ((p:ZMod q)*k)^2 = 0 := by
      linear_combination (k:ZMod q)*z
    rw [mul_pow,g,mul_zero]

theorem primitive_two (u : χ.IsPrimitive) (v : χ^2 = 1) : ¬ 16 ∣ q := by
  rintro ⟨k,b⟩
  have d : 8*k < q := by have := NeZero.pos q;omega
  apply no_kernel_square u v (show 8*k ∣ q from ⟨2,by omega⟩) d ((4:ZMod q)*k)
  · push_cast;ring
  · rw [← show (↑(4*k):ZMod q) = 4*k by push_cast;rfl,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨k,by rw [b];ring⟩
end Explicit.Distribution
