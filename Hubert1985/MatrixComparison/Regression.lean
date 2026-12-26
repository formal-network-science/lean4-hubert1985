module

public import Hubert1985.Basic.Statistics.LeastSquares
public import Hubert1985.MatrixComparison.CrossProduct
public import Hubert1985.RandIndex.MoreyAgresti

/-! # Section 3.0.2: a regression-based measure of correspondence

The entries of one 0-1 matrix of Table 4 are predicted from those of the other by least squares. The
two regression coefficients are indices corrected for chance, and their geometric mean is, up to its
sign, the correlation between the off-diagonal entries. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The regression coefficient `b_QP`, for the prediction of the entries of `Q` from those of `P`:
`(T - P Q / N) / (P (1 - P / N))`, for `T = ∑ C(n_{ij}, 2)`, `P = ∑ C(n_{i.}, 2)`,
`Q = ∑ C(n_{.j}, 2)` and `N = C(n, 2)`. -/
noncomputable def bQP (u : S → ι) (v : S → κ) : ℝ :=
  (withinBoth u v - within u * within v / numPairs S) / (within u * (1 - within u / numPairs S))

/-- The regression coefficient `b_PQ`, for the prediction of the entries of `P` from those of `Q`:
the same form with `∑ C(n_{.j}, 2)` in place of `∑ C(n_{i.}, 2)` in the denominator. -/
noncomputable def bPQ (u : S → ι) (v : S → κ) : ℝ :=
  (withinBoth u v - within u * within v / numPairs S) / (within v * (1 - within v / numPairs S))

omit [DecidableEq S] in
theorem withinBoth_comm (u : S → ι) (v : S → κ) : withinBoth u v = withinBoth v u := by
  rw [withinBoth, withinBoth, sum_comm]
  simp only [cell_comm u v]

omit [DecidableEq S] in
theorem bPQ_eq (u : S → ι) (v : S → κ) : bPQ u v = bQP v u := by
  rw [bPQ, bQP, withinBoth_comm, mul_comm (within u)]

omit [DecidableEq S] in
theorem withinBoth_self (u : S → ι) : withinBoth u u = within u :=
  le_antisymm (withinBoth_le_left u u) (by
    rw [← typeI_eq, ← card_filter_together_cast, typeI]
    simp)

/-! ### Sums over the off-diagonal entries -/

omit [DecidableEq S] in
theorem card_offDiag : (#(univ : Finset S).offDiag : ℝ) = 2 * numPairs S := by
  rw [offDiag_card, card_univ, numPairs_eq, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

/-- The sum of the products of the off-diagonal entries of the two matrices. -/
theorem sum_offDiag_mul (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    ∑ x ∈ (univ : Finset S).offDiag,
      proximity u same x.1 x.2 * proximity w same (ψ x.1) (ψ x.2) = 2 * withinBoth u (w ∘ ψ) := by
  rw [← crossProduct_same, crossProduct_eq_sum_offDiag]
  refine sum_congr rfl fun x hx => ?_
  rw [proximity, ite_eq_right (by simpa using hx)]

theorem sum_offDiag_same (u : S → ι) (ψ : Equiv.Perm S) :
    ∑ x ∈ (univ : Finset S).offDiag, proximity u same (ψ x.1) (ψ x.2) = 2 * within u := by
  have h := sum_offDiag_mul (u ∘ ψ) u ψ
  rw [withinBoth_self, within_eq_of_classSize_eq (classSize_comp u ψ)] at h
  rw [← h]
  refine sum_congr rfl fun x _ => ?_
  simp only [proximity, same, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp

theorem covariation_entries (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    LeastSquares.covariation (univ : Finset S).offDiag (fun x => proximity u same x.1 x.2)
        (fun x => proximity w same (ψ x.1) (ψ x.2)) =
      4 * (numPairs S * withinBoth u (w ∘ ψ) - within u * within w) := by
  have h := sum_offDiag_same u 1
  simp only [Equiv.Perm.coe_one, id_eq] at h
  rw [LeastSquares.covariation, card_offDiag, sum_offDiag_mul, sum_offDiag_same, h]
  ring

theorem covariation_entries_self (w : S → κ) (ψ : Equiv.Perm S) :
    LeastSquares.covariation (univ : Finset S).offDiag (fun x => proximity w same (ψ x.1) (ψ x.2))
        (fun x => proximity w same (ψ x.1) (ψ x.2)) =
      4 * (within w * (numPairs S - within w)) := by
  have h : ∀ x : S × S, proximity w same (ψ x.1) (ψ x.2) * proximity w same (ψ x.1) (ψ x.2) =
      proximity w same (ψ x.1) (ψ x.2) := fun x => by
    simp only [proximity, same]; split_ifs <;> simp
  rw [LeastSquares.covariation, card_offDiag]
  simp only [h]
  rw [sum_offDiag_same]
  ring

omit [DecidableEq S] in
theorem bQP_eq_div (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    bQP u v = 4 * (numPairs S * withinBoth u v - within u * within v) /
      (4 * (within u * (numPairs S - within u))) := by
  have hN := (numPairs_pos hn).ne'
  rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0), bQP, ← mul_div_mul_left _ _ hN]
  congr 1
  · field_simp
  · field_simp

omit [DecidableEq S] in
theorem bPQ_eq_div (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    bPQ u v = 4 * (numPairs S * withinBoth u v - within u * within v) /
      (4 * (within v * (numPairs S - within v))) := by
  rw [bPQ_eq, bQP_eq_div hn, withinBoth_comm, mul_comm (within v) (within u)]

/-! ### The regression coefficients -/

/-- **Section 3.0.2** (`bQP`): `b_QP` is the slope of the least-squares line, the covariation of the
off-diagonal entries of `P` and `Q` divided by that of `P`. -/
theorem bQP_eq_slope (hn : 2 ≤ Fintype.card S) (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S) :
    bQP u (w ∘ ψ₀) = LeastSquares.slope (univ : Finset S).offDiag
      (fun x => proximity u same x.1 x.2) (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) := by
  have hx := covariation_entries_self u 1
  simp only [Equiv.Perm.coe_one, id_eq] at hx
  rw [LeastSquares.slope, covariation_entries, hx, bQP_eq_div hn,
    within_eq_of_classSize_eq (classSize_comp w ψ₀)]

/-- **Section 3.0.2** (`bQP`): `b_PQ` is the slope of the least-squares line for the prediction of
the entries of `P` from those of `Q`. -/
theorem bPQ_eq_slope (hn : 2 ≤ Fintype.card S) (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S) :
    bPQ u (w ∘ ψ₀) = LeastSquares.slope (univ : Finset S).offDiag
      (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) (fun x => proximity u same x.1 x.2) := by
  rw [LeastSquares.slope, LeastSquares.covariation_comm, covariation_entries,
    covariation_entries_self, bPQ_eq_div hn, within_eq_of_classSize_eq (classSize_comp w ψ₀)]

/-- **Section 3.0.2** (`bQP`): the prediction of the entries of `Q` from those of `P` by least
squares has the regression coefficient `b_QP`. The entries of `P` are not all equal: some pair of
objects is within a class of `U`, and some is not. -/
theorem regression_bQP (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S) (h0 : within u ≠ 0)
    (h1 : within u ≠ numPairs S) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (univ : Finset S).offDiag (fun x => proximity u same x.1 x.2)
      (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) a b) ↔ b = bQP u (w ∘ ψ₀) := by
  have hn : 2 ≤ Fintype.card S := by
    by_contra h
    have h2 : numPairs S = 0 := by
      rw [numPairs, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    exact h0 (le_antisymm (h2 ▸ within_le_numPairs u) (within_nonneg u))
  have hx := covariation_entries_self u 1
  simp only [Equiv.Perm.coe_one, id_eq] at hx
  have hne : LeastSquares.covariation (univ : Finset S).offDiag (fun x => proximity u same x.1 x.2)
      (fun x => proximity u same x.1 x.2) ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))
  simp only [IsLeastSquaresLine, LeastSquares.isLeast_iff _ _ _ hne, bQP_eq_slope hn]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- **Section 3.0.2** (`bQP`): the prediction of the entries of `P` from those of `Q` has the
regression coefficient `b_PQ`. -/
theorem regression_bPQ (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S) (h0 : within w ≠ 0)
    (h1 : within w ≠ numPairs S) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (univ : Finset S).offDiag
      (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) (fun x => proximity u same x.1 x.2) a b) ↔
        b = bPQ u (w ∘ ψ₀) := by
  have hn : 2 ≤ Fintype.card S := by
    by_contra h
    have h2 : numPairs S = 0 := by
      rw [numPairs, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    exact h0 (le_antisymm (h2 ▸ within_le_numPairs w) (within_nonneg w))
  have hne : LeastSquares.covariation (univ : Finset S).offDiag
      (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2))
      (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) ≠ 0 := by
    rw [covariation_entries_self]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))
  simp only [IsLeastSquaresLine, LeastSquares.isLeast_iff _ _ _ hne, bPQ_eq_slope hn]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-! ### Corrections for chance -/

/-- **Section 3.0.2** (`bQP-corrected`): `b_QP` has the general form (4) of an index corrected for
chance, with the bound `P (1 + (Q - P) / N)` as the maximum index. -/
theorem bQP_eq_corrected (u : S → ι) (v : S → κ) :
    bQP u v = corrected (withinBoth u v)
      (within u * (1 + (within v - within u) / numPairs S)) (nullMean u v withinBoth) := by
  rw [equation2, bQP, corrected]
  congr 1
  ring

/-- **Section 3.0.2** (`bQP-corrected`): `b_PQ` has the general form (4), with the bound
`Q (1 + (P - Q) / N)` as the maximum index. -/
theorem bPQ_eq_corrected (u : S → ι) (v : S → κ) :
    bPQ u v = corrected (withinBoth u v)
      (within v * (1 + (within u - within v) / numPairs S)) (nullMean u v withinBoth) := by
  rw [equation2, bPQ, corrected]
  congr 1
  ring

omit [DecidableEq S] in
/-- **Section 3.0.2** (`bQP-corrected`): `P (1 + (Q - P) / N)` is a bound on the number of object
pairs of type (i). -/
theorem withinBoth_le_bQP_bound (u : S → ι) (v : S → κ) :
    withinBoth u v ≤ within u * (1 + (within v - within u) / numPairs S) := by
  have h1 := withinBoth_le_left u v
  have h2 := withinBoth_le_right u v
  have h3 := within_le_numPairs u
  have h4 := within_nonneg u
  rcases (numPairs_nonneg (S := S)).eq_or_lt with h | h
  · rw [← h, div_zero, add_zero, mul_one]; exact h1
  · rw [show within u * (1 + (within v - within u) / numPairs S) =
      (within u * numPairs S + within u * (within v - within u)) / numPairs S by field_simp,
      le_div_iff₀ h]
    rcases le_total (within u) (within v) with h5 | h5
    · nlinarith [mul_nonneg h4 (sub_nonneg.mpr h5)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h3)]

omit [DecidableEq S] in
/-- **Section 3.0.2** (`bQP-corrected`): `Q (1 + (P - Q) / N)` is a bound on the number of object
pairs of type (i). -/
theorem withinBoth_le_bPQ_bound (u : S → ι) (v : S → κ) :
    withinBoth u v ≤ within v * (1 + (within u - within v) / numPairs S) := by
  rw [withinBoth_comm]; exact withinBoth_le_bQP_bound v u

omit [DecidableEq S] in
/-- **Section 3.0.2** (`bQP-corrected`): `b_QP` is bounded above by 1. -/
theorem bQP_le_one (u : S → ι) (v : S → κ) : bQP u v ≤ 1 := by
  have h1 := withinBoth_le_bQP_bound u v
  have h2 : 0 ≤ within u * (1 - within u / numPairs S) :=
    mul_nonneg (within_nonneg u)
      (sub_nonneg.mpr (div_le_one_of_le₀ (within_le_numPairs u) numPairs_nonneg))
  refine div_le_one_of_le₀ ?_ h2
  have h3 : within u * (1 + (within v - within u) / numPairs S) -
    within u * within v / numPairs S = within u * (1 - within u / numPairs S) := by ring
  linarith

omit [DecidableEq S] in
/-- **Section 3.0.2** (`bQP-corrected`): `b_PQ` is bounded above by 1. -/
theorem bPQ_le_one (u : S → ι) (v : S → κ) : bPQ u v ≤ 1 := by
  rw [bPQ_eq]; exact bQP_le_one v u

/-- **Section 3.0.2** (`bQP-corrected`): `b_QP` is corrected for chance: its expectation is 0. -/
theorem nullMean_bQP (u : S → ι) (v : S → κ) : nullMean u v bQP = 0 := by
  rw [← nullMean_corrected u v withinBoth (within u * (1 + (within v - within u) / numPairs S))]
  refine nullMean_congr u v fun u' v' hu hv => ?_
  rw [bQP_eq_corrected, equation2, equation2, within_eq_of_classSize_eq hu,
    within_eq_of_classSize_eq hv]

/-- **Section 3.0.2** (`bQP-corrected`): `b_PQ` is corrected for chance: its expectation is 0. -/
theorem nullMean_bPQ (u : S → ι) (v : S → κ) : nullMean u v bPQ = 0 := by
  rw [← nullMean_corrected u v withinBoth (within v * (1 + (within u - within v) / numPairs S))]
  refine nullMean_congr u v fun u' v' hu hv => ?_
  rw [bPQ_eq_corrected, equation2, equation2, within_eq_of_classSize_eq hu,
    within_eq_of_classSize_eq hv]

/-! ### The correlation -/

/-- **Section 3.0.2** (`correlation`): the geometric mean of the two regression coefficients is the
absolute value of the correlation between the off-diagonal entries of `P` and `Q`. -/
theorem geometric_mean_eq_abs_correlation (hn : 2 ≤ Fintype.card S) (u : S → ι) (w : S → κ)
    (ψ₀ : Equiv.Perm S) :
    √(bQP u (w ∘ ψ₀) * bPQ u (w ∘ ψ₀)) =
      |LeastSquares.correlation (univ : Finset S).offDiag (fun x => proximity u same x.1 x.2)
        (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2))| := by
  rw [LeastSquares.abs_correlation, bQP_eq_slope hn, bPQ_eq_slope hn]

/-- **Section 3.0.2** (`correlation`): the correlation has the sign of `T - E(T)`: it is the
geometric mean of the two regression coefficients when `T` is at least its expectation, and its
opposite otherwise. -/
theorem correlation_nonneg_iff (hn : 2 ≤ Fintype.card S) (u : S → ι) (w : S → κ)
    (ψ₀ : Equiv.Perm S) (hu : within u ≠ 0 ∧ within u ≠ numPairs S)
    (hw : within w ≠ 0 ∧ within w ≠ numPairs S) :
    0 ≤ LeastSquares.correlation (univ : Finset S).offDiag (fun x => proximity u same x.1 x.2)
        (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) ↔
      nullMean u (w ∘ ψ₀) withinBoth ≤ withinBoth u (w ∘ ψ₀) := by
  have hN := numPairs_pos hn
  have hx := covariation_entries_self u 1
  simp only [Equiv.Perm.coe_one, id_eq] at hx
  have p : ∀ {a : ℝ}, 0 ≤ a → a ≤ numPairs S → a ≠ 0 ∧ a ≠ numPairs S →
      0 < 4 * (a * (numPairs S - a)) := fun h0 h1 h2 =>
    mul_pos (by norm_num) (mul_pos (h0.lt_of_ne' h2.1) (sub_pos.mpr (h1.lt_of_ne h2.2)))
  have hpos : 0 < √(4 * (within u * (numPairs S - within u)) *
      (4 * (within w * (numPairs S - within w)))) :=
    Real.sqrt_pos.mpr (mul_pos (p (within_nonneg u) (within_le_numPairs u) hu)
      (p (within_nonneg w) (within_le_numPairs w) hw))
  rw [LeastSquares.correlation, covariation_entries, hx, covariation_entries_self,
    le_div_iff₀ hpos, zero_mul, equation2, within_eq_of_classSize_eq (classSize_comp w ψ₀),
    div_le_iff₀ hN]
  constructor <;> intro h <;> linarith

/-- **Section 3.0.2** (`correlation`): the correlation is also, in absolute value, the geometric
mean of the two indices of Wallace corrected for chance: the products of the two pairs of indices
are equal. -/
theorem bQP_mul_bPQ (u : S → ι) (v : S → κ) :
    bQP u v * bPQ u v =
      corrected (withinBoth u v / within u) 1
          (nullMean u v fun u' v' => withinBoth u' v' / within u') *
        corrected (withinBoth u v / within v) 1
          (nullMean u v fun u' v' => withinBoth u' v' / within v') := by
  rw [corrected_wallace, corrected_wallace', equation2, bQP, bPQ, corrected, corrected,
    div_mul_div_comm, div_mul_div_comm]
  congr 1
  ring

/-- **Section 3.0.2** (`correlation`): the two constituent components are different: for Table 3,
`b_QP` and `b_PQ` are `1/9` and `3/22`, and the two corrected indices of Wallace are `1/11` and
`1/6`. -/
theorem table3_regression :
    bQP table3U table3V = 1 / 9 ∧ bPQ table3U table3V = 3 / 22 ∧
      corrected (withinBoth table3U table3V / within table3U) 1
        (nullMean table3U table3V fun u' v' => withinBoth u' v' / within u') = 1 / 11 ∧
      corrected (withinBoth table3U table3V / within table3V) 1
        (nullMean table3U table3V fun u' v' => withinBoth u' v' / within v') = 1 / 6 := by
  rw [corrected_wallace, corrected_wallace', equation2, bQP, bPQ, corrected, corrected,
    table3_numPairs, table3_within.1,
    table3_within.2.1, table3_within.2.2]
  norm_num

end Hubert1985
