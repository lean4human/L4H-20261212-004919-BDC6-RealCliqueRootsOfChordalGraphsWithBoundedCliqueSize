import Mathlib

namespace ChordalClique

theorem quadratic_real (m b : ℕ) (hb : b < m) (z : ℂ)
    (h : 1 + (m : ℂ) * z + (b : ℂ) * z ^ 2 = 0) : z.im = 0 := by
  by_contra hn
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [pow_two] at hi hr
  have he : (m : ℝ) + 2 * b * z.re = 0 := by
    apply (mul_eq_zero.mp (show ((m : ℝ) + 2 * b * z.re) * z.im = 0 by
      linarith only [hi])).resolve_right hn
  have hm : (b : ℝ) + 1 ≤ m := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by
    by_contra! hle
    have hz : (b : ℝ) = 0 := le_antisymm hle (by positivity)
    rw [hz] at he hm
    linarith
  have hd : 0 ≤ (m : ℝ) ^ 2 - 4 * b := by
    nlinarith [sq_nonneg ((m : ℝ) - 2)]
  have hpos : 0 < (b : ℝ)^2 * z.im^2 :=
    mul_pos (sq_pos_of_pos hb0) (sq_pos_of_ne_zero hn)
  have heq : (m : ℝ)^2 - 4 * b + 4 * b^2 * z.im^2 = 0 := by
    linear_combination (m + 2 * (b : ℝ) * z.re) * he - 4 * (b : ℝ) * hr
  linarith

theorem factored_real (l m b : ℕ) (hb : b < m) (z : ℂ)
    (h : (1 + z)^l * (1 + (m : ℂ) * z + (b : ℂ) * z^2) = 0) : z.im = 0 := by
  rcases mul_eq_zero.mp h with hp | hq
  · have hz : 1 + z = 0 := eq_zero_of_pow_eq_zero hp
    simpa using congrArg Complex.im hz
  · exact quadratic_real m b hb z hq

end ChordalClique
