module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # The least-squares line of finitely many observations

For the observations `(x k, y k)`, `k ∈ s`, with `x` not constant on `s`.

* `LeastSquares.isLeast_iff`: a line has the least sum of squared errors exactly when its slope is
  `slope s x y` and it goes through the point of the means.
* `LeastSquares.correlation`, `LeastSquares.correlation_sq`: the square of the correlation is the
  product of the slopes of the two regressions, of `y` on `x` and of `x` on `y`. -/

@[expose] public section

open Finset

namespace LeastSquares

variable {α : Type*} (s : Finset α) (x y : α → ℝ)

/-- `|s| ∑ x y - ∑ x ∑ y`, which is `|s|²` times the covariance. -/
def covariation : ℝ := #s * ∑ k ∈ s, x k * y k - (∑ k ∈ s, x k) * ∑ k ∈ s, y k

/-- The slope of the regression of `y` on `x`: the covariance over the variance of `x`. -/
noncomputable def slope : ℝ := covariation s x y / covariation s x x

/-- The correlation: the covariance over the product of the standard deviations. -/
noncomputable def correlation : ℝ :=
  covariation s x y / √(covariation s x x * covariation s y y)

theorem covariation_comm : covariation s x y = covariation s y x := by
  simp only [covariation, mul_comm (x _), mul_comm (∑ k ∈ s, x k)]

/-- The covariation is `|s|` times the sum of the products of the deviations from the means. -/
theorem covariation_eq (hs : s.Nonempty) :
    covariation s x y =
      #s * ∑ k ∈ s, (x k - (∑ l ∈ s, x l) / #s) * (y k - (∑ l ∈ s, y l) / #s) := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have h : ∀ k, (x k - (∑ l ∈ s, x l) / #s) * (y k - (∑ l ∈ s, y l) / #s) =
      x k * y k - x k * ((∑ l ∈ s, y l) / #s) - (∑ l ∈ s, x l) / #s * y k +
        (∑ l ∈ s, x l) / #s * ((∑ l ∈ s, y l) / #s) := fun k => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
    covariation]
  field_simp
  ring

theorem covariation_self_nonneg : 0 ≤ covariation s x x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [covariation]
  · rw [covariation_eq s x x hs]
    exact mul_nonneg (by positivity) (sum_nonneg fun k _ => mul_self_nonneg _)

variable {s x} in
theorem covariation_self_eq_zero {c : ℝ} (h : ∀ k ∈ s, x k = c) : covariation s x x = 0 := by
  rw [covariation, sum_congr rfl fun k hk => by rw [h k hk], sum_congr rfl fun k hk => h k hk]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- A line has the least sum of squared errors exactly when it goes through the point of the means
and its slope is the covariance over the variance of `x`. -/
theorem isLeast_iff (hx : covariation s x x ≠ 0) (a b : ℝ) :
    (∀ a' b', ∑ k ∈ s, (y k - (a + b * x k)) ^ 2 ≤ ∑ k ∈ s, (y k - (a' + b' * x k)) ^ 2) ↔
      b = slope s x y ∧ a = (∑ k ∈ s, y k) / #s - b * ((∑ k ∈ s, x k) / #s) := by
  have hs : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hx (by simp [h, covariation])
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  set b₀ := slope s x y with hb₀
  set a₀ := (∑ k ∈ s, y k) / #s - b₀ * ((∑ k ∈ s, x k) / #s) with ha₀
  -- the normal equations
  have hbx : b₀ * covariation s x x = covariation s x y := div_mul_cancel₀ _ hx
  have n1 : ∑ k ∈ s, (y k - (a₀ + b₀ * x k)) = 0 := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [ha₀]; field_simp; ring
  have n2 : ∑ k ∈ s, x k * (y k - (a₀ + b₀ * x k)) = 0 := by
    have h : ∀ k, x k * (y k - (a₀ + b₀ * x k)) = x k * y k - x k * a₀ - b₀ * (x k * x k) :=
      fun k => by ring
    simp only [h, sum_sub_distrib, ← mul_sum, ← sum_mul]
    have ha : (#s : ℝ) * a₀ = ∑ k ∈ s, y k - b₀ * ∑ k ∈ s, x k := by rw [ha₀]; field_simp
    rw [covariation, covariation] at hbx
    refine mul_left_cancel₀ hc ?_
    linear_combination -(∑ k ∈ s, x k) * ha - hbx
  -- the sum of squared errors around the least one
  have key : ∀ a' b', ∑ k ∈ s, (y k - (a' + b' * x k)) ^ 2 =
      ∑ k ∈ s, (y k - (a₀ + b₀ * x k)) ^ 2 + ∑ k ∈ s, ((a' - a₀) + (b' - b₀) * x k) ^ 2 := by
    intro a' b'
    have h : ∀ k, (y k - (a' + b' * x k)) ^ 2 = (y k - (a₀ + b₀ * x k)) ^ 2 +
        ((a' - a₀) + (b' - b₀) * x k) ^ 2 - 2 * (a' - a₀) * (y k - (a₀ + b₀ * x k)) -
        2 * (b' - b₀) * (x k * (y k - (a₀ + b₀ * x k))) := fun k => by ring
    simp only [h, sum_sub_distrib, sum_add_distrib (s := s), ← mul_sum] at *
    rw [n1, n2]; ring
  constructor
  · intro h
    have h1 := h a₀ b₀
    rw [key a b] at h1
    have h2 : ∑ k ∈ s, ((a - a₀) + (b - b₀) * x k) ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun k _ => sq_nonneg _)
    rw [sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _] at h2
    have h3 : ∀ k ∈ s, (a - a₀) + (b - b₀) * x k = 0 := fun k hk => by simpa using h2 k hk
    have h4 : b = b₀ := by
      by_contra hb
      have hb' : b - b₀ ≠ 0 := sub_ne_zero.mpr hb
      refine hx (covariation_self_eq_zero (c := -(a - a₀) / (b - b₀)) fun k hk => ?_)
      rw [eq_div_iff hb']
      linarith [h3 k hk]
    obtain ⟨k, hk⟩ := hs
    have h5 := h3 k hk
    rw [h4, sub_self, zero_mul, add_zero, sub_eq_zero] at h5
    exact ⟨h4, by rw [h5, h4]⟩
  · rintro ⟨rfl, h2⟩ a' b'
    rw [h2, key a' b']
    linarith [sum_nonneg (s := s) fun k _ => sq_nonneg ((a' - a₀) + (b' - b₀) * x k)]

/-- The square of the correlation is the product of the slopes of the two regressions. -/
theorem correlation_sq : correlation s x y ^ 2 = slope s x y * slope s y x := by
  rw [correlation, slope, slope, div_pow, Real.sq_sqrt (mul_nonneg (covariation_self_nonneg s x)
    (covariation_self_nonneg s y)), covariation_comm s y x, div_mul_div_comm, sq]

/-- The absolute value of the correlation is the geometric mean of the slopes of the two
regressions. -/
theorem abs_correlation : |correlation s x y| = √(slope s x y * slope s y x) := by
  rw [← correlation_sq, Real.sqrt_sq_eq_abs]

end LeastSquares
