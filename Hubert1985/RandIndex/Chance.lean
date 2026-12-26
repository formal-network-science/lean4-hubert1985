module

public import Hubert1985.RandIndex.NullModel
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Section 2.1: corrections for chance

The expectation of the number of object pairs of type (i) under the null model (Eq. (2)), that of
Rand's index (Eq. (3)), the general form of an index corrected for chance (Eq. (4)) and the adjusted
Rand index (Eq. (5)); the choice of the base and of the maximum index; the corrected versions of the
indices of Wallace and of Fowlkes and Mallows. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ### Expectations under the null model -/

theorem nullMean_congr (u : S → ι) (v : S → κ) {f g : (S → ι) → (S → κ) → ℝ}
    (h : ∀ u' v', classSize u' = classSize u → classSize v' = classSize v → f u' v' = g u' v') :
    nullMean u v f = nullMean u v g :=
  expect_congr rfl fun p hp => by
    obtain ⟨h1, h2⟩ : classSize p.1 = classSize u ∧ classSize p.2 = classSize v := by
      simpa [nullModel] using hp
    exact h _ _ h1 h2

theorem nullMean_const (u : S → ι) (v : S → κ) (c : ℝ) : nullMean u v (fun _ _ => c) = c :=
  expect_const (nullModel_nonempty u v) c

/-- The expectation of a linear transformation of an index. -/
theorem nullMean_linear (u : S → ι) (v : S → κ) (f : (S → ι) → (S → κ) → ℝ) (c d : ℝ) :
    nullMean u v (fun u' v' => c * f u' v' + d) = c * nullMean u v f + d := by
  rw [nullMean, expect_add_distrib, expect_const (nullModel_nonempty u v), ← mul_expect, nullMean]

omit [DecidableEq S] in
theorem within_eq_of_classSize_eq {u u' : S → ι} (h : classSize u' = classSize u) :
    within u' = within u := by simp only [within, h]

/-- **Eq. (2)** (`eq2`): under the null model,
`E(∑ C(n_{ij}, 2)) = ∑ C(n_{i.}, 2) ∑ C(n_{.j}, 2) / C(n, 2)`, the expected number of object pairs
of type (i). -/
theorem equation2 (u : S → ι) (v : S → κ) :
    nullMean u v withinBoth = within u * within v / numPairs S := by
  have hc : ∀ m : ℕ, ((m.descFactorial 2 : ℕ) : ℝ) = 2 * (m.choose 2 : ℝ) := fun m => by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
  have h := nullMean_sum_descFactorial u v
  simp only [hc, ← mul_sum] at h
  have h2 := nullMean_linear u v withinBoth 2 0
  simp only [add_zero, withinBoth] at h2
  rw [h2] at h
  refine mul_left_cancel₀ two_ne_zero (h.trans ?_)
  rw [within, within, numPairs, mul_mul_mul_comm, mul_assoc, mul_div_mul_left _ _ two_ne_zero,
    mul_div_assoc]

/-- **Section 2.1** (`cell-mean`): the expected number of objects in a cell is the number of objects
in its row times the number of objects in its column, divided by `n`. -/
theorem cell_mean (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    nullMean u v (fun u' v' => (cell u' v' i j : ℝ)) =
      classSize u i * classSize v j / Fintype.card S := by
  simpa using nullMean_descFactorial u v 1 i j

/-- **Section 2.1** (`eq2-cell`): the expected number of object pairs of type (i) attributable to a
cell, `E(C(n_{ij}, 2)) = C(n_{i.}, 2) C(n_{.j}, 2) / C(n, 2)`. -/
theorem equation2_cell (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    nullMean u v (fun u' v' => ((cell u' v' i j).choose 2 : ℝ)) =
      ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2 := by
  have hc : ∀ m : ℕ, ((m.descFactorial 2 : ℕ) : ℝ) = 2 * (m.choose 2 : ℝ) := fun m => by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
  have h := nullMean_descFactorial u v 2 i j
  simp only [hc] at h
  have h2 := nullMean_linear u v (fun u' v' => ((cell u' v' i j).choose 2 : ℝ)) 2 0
  simp only [add_zero] at h2
  rw [h2, mul_mul_mul_comm, mul_assoc, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- **Eq. (3)** (`eq3`): the expectation of Rand's index, `E(A / C(n, 2)) = 1 + 2 ∑ C(n_{i.}, 2) ∑
C(n_{.j}, 2) / C(n, 2)² - (∑ C(n_{i.}, 2) + ∑ C(n_{.j}, 2)) / C(n, 2)`. -/
theorem equation3 (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => agreements u' v' / numPairs S) =
      1 + 2 * (within u * within v) / numPairs S ^ 2 - (within u + within v) / numPairs S := by
  have hN := (numPairs_pos hn).ne'
  rw [nullMean_congr u v (g := fun u' v' => 2 / numPairs S * withinBoth u' v' +
    (1 - (within u + within v) / numPairs S)) fun u' v' hu hv => by
      rw [equation1_choose, within_eq_of_classSize_eq hu, within_eq_of_classSize_eq hv]
      field_simp; ring, nullMean_linear, equation2]
  field_simp; ring

/-! ### The general form of an index corrected for chance -/

/-- **Eq. (4)** (`eq4`): an index corrected for chance is bounded above by 1. -/
theorem corrected_le_one {index maximum expected : ℝ} (h : index ≤ maximum)
    (hE : expected < maximum) : corrected index maximum expected ≤ 1 := by
  rw [corrected, div_le_one (sub_pos.mpr hE)]
  linarith

/-- **Eq. (4)** (`eq4`): an index corrected for chance has the value 1 exactly at the maximum index.
-/
theorem corrected_eq_one_iff {index maximum expected : ℝ} (hE : expected ≠ maximum) :
    corrected index maximum expected = 1 ↔ index = maximum := by
  rw [corrected, div_eq_one_iff_eq (sub_ne_zero.mpr hE.symm), sub_left_inj]

/-- **Eq. (4)** (`eq4`): an index corrected for chance takes on the value 0 when the index equals
its expected value. -/
theorem corrected_eq_zero_iff {index maximum expected : ℝ} (hE : expected ≠ maximum) :
    corrected index maximum expected = 0 ↔ index = expected := by
  rw [corrected, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hE.symm), sub_eq_zero]

/-- **Eq. (4)** (`eq4`): the expectation of an index corrected for chance is 0, whatever the bound
that stands for the maximum index. -/
theorem nullMean_corrected (u : S → ι) (v : S → κ) (f : (S → ι) → (S → κ) → ℝ) (maximum : ℝ) :
    nullMean u v (fun u' v' => corrected (f u' v') maximum (nullMean u v f)) = 0 := by
  have h := nullMean_linear u v f (maximum - nullMean u v f)⁻¹
    (-((maximum - nullMean u v f)⁻¹ * nullMean u v f))
  rw [add_neg_cancel] at h
  rw [← h]
  congr 1
  funext u' v'
  rw [corrected]; ring

/-- **Section 2.1** (`eq4-invariant`): the form (4) is invariant under the linear transformations
`x ↦ c x + d` of the raw index. The transformation is positive when `0 < c`; when `c < 0`, it takes
the maximum index to the minimum one, and the form (4) with the minimum in place of the maximum
reverses the direction of the index. -/
theorem corrected_linear {c : ℝ} (hc : c ≠ 0) (d index maximum expected : ℝ) :
    corrected (c * index + d) (c * maximum + d) (c * expected + d) =
      corrected index maximum expected := by
  rw [corrected, corrected,
    show c * index + d - (c * expected + d) = c * (index - expected) by ring,
    show c * maximum + d - (c * expected + d) = c * (maximum - expected) by ring,
    mul_div_mul_left _ _ hc]

/-- **Eq. (5)** (`eq5`): the adjusted Rand index is Rand's index corrected for chance, with the
maximum index 1. -/
theorem equation5 (u : S → ι) (v : S → κ) :
    corrected (agreements u v / numPairs S) 1
      (nullMean u v fun u' v' => agreements u' v' / numPairs S) = adjustedRand u v := by
  by_cases hn : 2 ≤ Fintype.card S
  · have hN := (numPairs_pos hn).ne'
    have h : adjustedRand u v = _ :=
      (mul_div_mul_left _ _ (div_ne_zero two_ne_zero hN)).symm
    rw [equation3 hn, equation1_choose, h, corrected]
    congr 1
    · field_simp; ring
    · field_simp; ring
  · have h0 := numPairs_eq_zero hn
    have h1 : within u = 0 := le_antisymm (h0 ▸ within_le_numPairs u) (within_nonneg u)
    have h2 : within v = 0 := le_antisymm (h0 ▸ within_le_numPairs v) (within_nonneg v)
    simp only [h0, div_zero, nullMean_const, corrected, adjustedRand, h1, h2]
    norm_num

/-- **Eq. (5)** (`eq5`): the adjusted Rand index is the number of object pairs of type (i) corrected
for chance, with the bound `(∑ C(n_{i.}, 2) + ∑ C(n_{.j}, 2)) / 2` as the maximum index. -/
theorem adjustedRand_eq_corrected (u : S → ι) (v : S → κ) :
    adjustedRand u v =
      corrected (withinBoth u v) ((within u + within v) / 2) (nullMean u v withinBoth) := by
  rw [equation2]; rfl

/-! ### The bounds on the number of object pairs of type (i) -/

section Bounds

omit [DecidableEq S]

/-- **Section 2.1** (`sec2.1-bounds`): the minimum of `∑ C(n_{i.}, 2)` and `∑ C(n_{.j}, 2)` bounds
the number of object pairs of type (i). -/
theorem withinBoth_le_min (u : S → ι) (v : S → κ) :
    withinBoth u v ≤ min (within u) (within v) :=
  le_min (withinBoth_le_left u v) (withinBoth_le_right u v)

/-- **Section 2.1** (`sec2.1-bounds`): the term `(∑ C(n_{i.}, 2) + ∑ C(n_{.j}, 2)) / 2` of (5)
bounds the number of object pairs of type (i). -/
theorem withinBoth_le_mean (u : S → ι) (v : S → κ) :
    withinBoth u v ≤ (within u + within v) / 2 := by
  linarith [withinBoth_le_left u v, withinBoth_le_right u v]

/-- **Section 2.1** (`sec2.1-bounds`): the bound by the minimum is sharper than the bound by the
mean. -/
theorem min_within_le_mean (u : S → ι) (v : S → κ) :
    min (within u) (within v) ≤ (within u + within v) / 2 := by
  linarith [min_le_left (within u) (within v), min_le_right (within u) (within v)]

/-- **Section 2.1** (`sec2.1-bounds`): the bound by the minimum is strictly sharper than the bound
by the mean unless they agree because `∑ C(n_{i.}, 2) = ∑ C(n_{.j}, 2)`. -/
theorem min_within_lt_mean_iff (u : S → ι) (v : S → κ) :
    min (within u) (within v) < (within u + within v) / 2 ↔ within u ≠ within v := by
  rcases lt_trichotomy (within u) (within v) with h | h | h
  · rw [min_eq_left h.le]; exact ⟨fun _ => h.ne, fun _ => by linarith⟩
  · rw [h, min_self]; simp
  · rw [min_eq_right h.le]; exact ⟨fun _ => h.ne', fun _ => by linarith⟩

/-- **Section 2.1** (`sec2.1-bounds`): the bound of the direct correction of the measure of Fowlkes
and Mallows. -/
theorem withinBoth_le_sqrt (u : S → ι) (v : S → κ) :
    withinBoth u v ≤ √(within u * within v) :=
  Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul (withinBoth_le_left u v) (withinBoth_le_right u v) (withinBoth_nonneg u v)
      (within_nonneg u))

theorem expected_nonneg (u : S → ι) (v : S → κ) : 0 ≤ within u * within v / numPairs S :=
  div_nonneg (mul_nonneg (within_nonneg u) (within_nonneg v)) numPairs_nonneg

theorem expected_le_left (u : S → ι) (v : S → κ) :
    within u * within v / numPairs S ≤ within u := by
  rcases (numPairs_nonneg (S := S)).eq_or_lt with h | h
  · rw [← h, div_zero]; exact within_nonneg u
  · rw [div_le_iff₀ h]; exact mul_le_mul_of_nonneg_left (within_le_numPairs v) (within_nonneg u)

theorem expected_le_right (u : S → ι) (v : S → κ) :
    within u * within v / numPairs S ≤ within v := by
  rw [mul_comm]; exact expected_le_left v u

/-- **Eq. (5)** (`eq5`): the denominator of (5) is not 0, and it is then positive, unless both
partitions have one class or both have only classes with one object. -/
theorem expected_lt_mean_iff (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    within u * within v / numPairs S < (within u + within v) / 2 ↔
      ¬ (within u = 0 ∧ within v = 0) ∧ ¬ (within u = numPairs S ∧ within v = numPairs S) := by
  have hN := numPairs_pos hn
  have hP := within_nonneg u
  have hQ := within_nonneg v
  have hP' := within_le_numPairs u
  have hQ' := within_le_numPairs v
  constructor
  · intro h
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [h1, h2] at h; simp at h
    · rw [h1, h2, mul_div_assoc, div_self hN.ne'] at h; linarith
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ hN]
    by_contra hcon
    have h3 : within u * (numPairs S - within v) + within v * (numPairs S - within u) ≤ 0 := by
      linarith
    have h4 := mul_nonneg hP (sub_nonneg.mpr hQ')
    have h5 := mul_nonneg hQ (sub_nonneg.mpr hP')
    have h6 : within u * (numPairs S - within v) = 0 := by linarith
    have h7 : within v * (numPairs S - within u) = 0 := by linarith
    rcases mul_eq_zero.mp h6 with h8 | h8 <;> rcases mul_eq_zero.mp h7 with h9 | h9
    · exact h1 ⟨h8, h9⟩
    · rw [h8] at h9; linarith
    · rw [h9] at h8; linarith
    · exact h2 ⟨by linarith, by linarith⟩

end Bounds

/-- **Eq. (5)** (`eq5`): the adjusted Rand index is bounded above by 1, the maximum of Rand's
index. -/
theorem adjustedRand_le_one (u : S → ι) (v : S → κ) :
    adjustedRand u v ≤ 1 := by
  have h1 : ∀ (u' : S → ι) (v' : S → κ), (agreements u' v' : ℝ) / numPairs S ≤ 1 := fun u' v' =>
    div_le_one_of_le₀ (agreements_le_numPairs u' v') numPairs_nonneg
  have h2 : (nullMean u v fun u' v' => agreements u' v' / numPairs S) ≤ 1 :=
    expect_le (nullModel_nonempty u v) fun x _ => h1 x.1 x.2
  rw [← equation5]
  rcases h2.lt_or_eq with h | h
  · exact corrected_le_one (h1 u v) h
  · rw [corrected, h, sub_self, div_zero]
    exact zero_le_one

/-- **Eq. (5)** (`eq5`): the expectation of the adjusted Rand index is 0. -/
theorem nullMean_adjustedRand (u : S → ι) (v : S → κ) : nullMean u v adjustedRand = 0 := by
  rw [← nullMean_corrected u v withinBoth ((within u + within v) / 2)]
  refine nullMean_congr u v fun u' v' hu hv => ?_
  rw [equation2, adjustedRand, within_eq_of_classSize_eq hu, within_eq_of_classSize_eq hv,
    corrected]

/-! ### The choice of the base -/

/-- **Section 2.1** (`eq4-invariant`): because of the fixed marginal sums, the count of Table 2 that
is used as a base in (4) is irrelevant: each is a linear transformation `c T + d` of the number `T`
of object pairs of type (i), and gives the same index as `T`, whatever the bound on `T`. -/
theorem corrected_table2 (u : S → ι) (v : S → κ) (k : Fin 6) :
    ∃ c d : ℝ, c ≠ 0 ∧
      (∀ (u' : S → ι) (v' : S → κ), classSize u' = classSize u → classSize v' = classSize v →
        table2 k u' v' = c * withinBoth u' v' + d) ∧
      ∀ bound, corrected (table2 k u v) (c * bound + d) (nullMean u v (table2 k)) =
        corrected (withinBoth u v) bound (nullMean u v withinBoth) := by
  obtain ⟨c, d, hc, h⟩ := table2_linear_each_other (S := S) (classSize u) (classSize v) k 0
  have h0 : ∀ (u' : S → ι) (v' : S → κ), table2 0 u' v' = withinBoth u' v' := typeI_eq
  simp only [h0] at h
  refine ⟨c, d, hc, h, fun bound => ?_⟩
  rw [nullMean_congr u v h, nullMean_linear, h u v rfl rfl, corrected_linear hc]

/-- **Section 2.1** (`eq4-reversed`): with the disagreements, the pairs of types (iii) and (iv), as
a base, and the minimum index 0 in place of the maximum, the form (4) is the adjusted Rand index. -/
theorem corrected_disagreements (u : S → ι) (v : S → κ) :
    corrected (disagreements u v) 0 (nullMean u v fun u' v' => (disagreements u' v' : ℝ)) =
      adjustedRand u v := by
  rw [nullMean_congr u v (g := fun u' v' => -2 * withinBoth u' v' + (within u + within v))
    fun u' v' hu hv => by
      rw [disagreements_eq, within_eq_of_classSize_eq hu, within_eq_of_classSize_eq hv]; ring,
    nullMean_linear, adjustedRand_eq_corrected, disagreements_eq,
    ← corrected_linear (c := -2) (by norm_num) (within u + within v) (withinBoth u v)]
  congr 1 <;> ring

/-- **Section 2.1** (`eq4-reversed`): with the pairs of type (iii) alone and the minimum index 0,
the form (4) is the index that has the bound `∑ C(n_{.j}, 2)` in place of the mean of (5): Wallace's
second index, corrected for chance. -/
theorem corrected_typeIII (u : S → ι) (v : S → κ) :
    corrected (typeIII u v) 0 (nullMean u v fun u' v' => (typeIII u' v' : ℝ)) =
      corrected (withinBoth u v) (within v) (nullMean u v withinBoth) := by
  rw [nullMean_congr u v (g := fun u' v' => -1 * withinBoth u' v' + within v)
    fun u' v' hu hv => by rw [typeIII_eq, within_eq_of_classSize_eq hv]; ring,
    nullMean_linear, typeIII_eq,
    ← corrected_linear (c := -1) (by norm_num) (within v) (withinBoth u v)]
  congr 1 <;> ring

/-- **Section 2.1** (`eq4-reversed`): with the pairs of type (iv) alone and the minimum index 0, the
form (4) is the index that has the bound `∑ C(n_{i.}, 2)` in place of the mean of (5): Wallace's
first index, corrected for chance. -/
theorem corrected_typeIV (u : S → ι) (v : S → κ) :
    corrected (typeIV u v) 0 (nullMean u v fun u' v' => (typeIV u' v' : ℝ)) =
      corrected (withinBoth u v) (within u) (nullMean u v withinBoth) := by
  rw [nullMean_congr u v (g := fun u' v' => -1 * withinBoth u' v' + within u)
    fun u' v' hu hv => by rw [typeIV_eq, within_eq_of_classSize_eq hu]; ring,
    nullMean_linear, typeIV_eq,
    ← corrected_linear (c := -1) (by norm_num) (within u) (withinBoth u v)]
  congr 1 <;> ring

/-! ### The corrected indices of Wallace and of Fowlkes and Mallows -/

/-- **Section 2.1** (`sec2.1-wallace`): Wallace's first index, corrected for chance, is (5) with
`∑ C(n_{i.}, 2)` in place of the mean `(∑ C(n_{i.}, 2) + ∑ C(n_{.j}, 2)) / 2`: the form (4) for
`∑ C(n_{ij}, 2)`, with this bound as the maximum index. -/
theorem corrected_wallace (u : S → ι) (v : S → κ) :
    corrected (withinBoth u v / within u) 1
        (nullMean u v fun u' v' => withinBoth u' v' / within u') =
      corrected (withinBoth u v) (within u) (nullMean u v withinBoth) := by
  rw [nullMean_congr u v (g := fun u' v' => (within u)⁻¹ * withinBoth u' v' + 0)
    fun u' v' h _ => by rw [within_eq_of_classSize_eq h]; ring, nullMean_linear]
  by_cases hu : within u = 0
  · have h0 : withinBoth u v = 0 :=
      le_antisymm (hu ▸ withinBoth_le_left u v) (withinBoth_nonneg u v)
    rw [equation2, corrected, corrected, h0, hu]
    simp
  have h := corrected_linear (inv_ne_zero hu) 0 (withinBoth u v) (within u)
    (nullMean u v withinBoth)
  rw [inv_mul_cancel₀ hu, add_zero (1 : ℝ)] at h
  rw [show withinBoth u v / within u = (within u)⁻¹ * withinBoth u v + 0 by ring, h]

/-- **Section 2.1** (`sec2.1-wallace`): Wallace's second index, corrected for chance: (5) with
`∑ C(n_{.j}, 2)` in place of the mean. -/
theorem corrected_wallace' (u : S → ι) (v : S → κ) :
    corrected (withinBoth u v / within v) 1
        (nullMean u v fun u' v' => withinBoth u' v' / within v') =
      corrected (withinBoth u v) (within v) (nullMean u v withinBoth) := by
  rw [nullMean_congr u v (g := fun u' v' => (within v)⁻¹ * withinBoth u' v' + 0)
    fun u' v' _ h => by rw [within_eq_of_classSize_eq h]; ring, nullMean_linear]
  by_cases hv : within v = 0
  · have h0 : withinBoth u v = 0 :=
      le_antisymm (hv ▸ withinBoth_le_right u v) (withinBoth_nonneg u v)
    rw [equation2, corrected, corrected, h0, hv]
    simp
  have h := corrected_linear (inv_ne_zero hv) 0 (withinBoth u v) (within v)
    (nullMean u v withinBoth)
  rw [inv_mul_cancel₀ hv, add_zero (1 : ℝ)] at h
  rw [show withinBoth u v / within v = (within v)⁻¹ * withinBoth u v + 0 by ring, h]

/-- **Section 2.1** (`sec2.1-fm`), first version: the geometric mean of the two corrected indices of
Wallace is `|T - E(T)| / √((P - E(T)) (Q - E(T)))`, for `T = ∑ C(n_{ij}, 2)`, `P = ∑ C(n_{i.}, 2)`
and `Q = ∑ C(n_{.j}, 2)`. -/
theorem geometric_mean_corrected_wallace (u : S → ι) (v : S → κ) :
    √(corrected (withinBoth u v / within u) 1
          (nullMean u v fun u' v' => withinBoth u' v' / within u') *
        corrected (withinBoth u v / within v) 1
          (nullMean u v fun u' v' => withinBoth u' v' / within v')) =
      |withinBoth u v - nullMean u v withinBoth| /
        √((within u - nullMean u v withinBoth) * (within v - nullMean u v withinBoth)) := by
  have h1 : 0 ≤ within u - nullMean u v withinBoth := by
    rw [equation2]; linarith [expected_le_left u v]
  have h2 : 0 ≤ within v - nullMean u v withinBoth := by
    rw [equation2]; linarith [expected_le_right u v]
  rw [corrected_wallace, corrected_wallace', corrected, corrected, div_mul_div_comm,
    Real.sqrt_div' _ (mul_nonneg h1 h2),
    Real.sqrt_mul_self_eq_abs]

/-- **Section 2.1** (`sec2.1-fm`): the bound on `T` that the first version uses. -/
theorem withinBoth_le_geometric_bound (u : S → ι) (v : S → κ) :
    withinBoth u v ≤ nullMean u v withinBoth +
      √((within u - nullMean u v withinBoth) * (within v - nullMean u v withinBoth)) := by
  rcases le_total (withinBoth u v) (nullMean u v withinBoth) with h | h
  · linarith [Real.sqrt_nonneg
      ((within u - nullMean u v withinBoth) * (within v - nullMean u v withinBoth))]
  · have h1 := withinBoth_le_left u v
    have h2 := withinBoth_le_right u v
    have := Real.le_sqrt_of_sq_le (x := withinBoth u v - nullMean u v withinBoth)
      (y := (within u - nullMean u v withinBoth) * (within v - nullMean u v withinBoth)) (by
        rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    linarith

/-- **Section 2.1** (`sec2.1-fm`): the first version, when `T` is at least its expectation: the form
(4) for `T`, with the bound `E(T) + √((P - E(T)) (Q - E(T)))` as the maximum index. When `T < E(T)`,
the geometric mean is the absolute value of this index, which is negative. -/
theorem geometric_mean_eq_corrected (u : S → ι) (v : S → κ)
    (h : nullMean u v withinBoth ≤ withinBoth u v) :
    √(corrected (withinBoth u v / within u) 1
          (nullMean u v fun u' v' => withinBoth u' v' / within u') *
        corrected (withinBoth u v / within v) 1
          (nullMean u v fun u' v' => withinBoth u' v' / within v')) =
      corrected (withinBoth u v) (nullMean u v withinBoth +
        √((within u - nullMean u v withinBoth) * (within v - nullMean u v withinBoth)))
        (nullMean u v withinBoth) := by
  rw [geometric_mean_corrected_wallace, abs_of_nonneg (sub_nonneg.mpr h), corrected,
    add_sub_cancel_left]

/-- **Section 2.1** (`sec2.1-fm`), second version of the corrected measure of Fowlkes and Mallows:
the direct correction, which is (5) with `√(∑ C(n_{i.}, 2) ∑ C(n_{.j}, 2))` in place of the mean. -/
theorem corrected_fowlkesMallows (u : S → ι) (v : S → κ) :
    corrected (withinBoth u v / √(within u * within v)) 1
        (nullMean u v fun u' v' => withinBoth u' v' / √(within u' * within v')) =
      (withinBoth u v - within u * within v / numPairs S) /
        (√(within u * within v) - within u * within v / numPairs S) := by
  rw [nullMean_congr u v (g := fun u' v' => (√(within u * within v))⁻¹ * withinBoth u' v' + 0)
    fun u' v' h h' => by
      rw [within_eq_of_classSize_eq h, within_eq_of_classSize_eq h']; ring,
    nullMean_linear, equation2]
  by_cases hs : √(within u * within v) = 0
  · have h1 : within u * within v = 0 :=
      (Real.sqrt_eq_zero (mul_nonneg (within_nonneg u) (within_nonneg v))).mp hs
    have h0 : withinBoth u v = 0 := by
      refine le_antisymm ?_ (withinBoth_nonneg u v)
      rcases mul_eq_zero.mp h1 with h | h
      exacts [h ▸ withinBoth_le_left u v, h ▸ withinBoth_le_right u v]
    simp [corrected, h0, h1]
  have h := corrected_linear (inv_ne_zero hs) 0 (withinBoth u v) (√(within u * within v))
    (within u * within v / numPairs S)
  rw [inv_mul_cancel₀ hs, add_zero (1 : ℝ)] at h
  rw [show withinBoth u v / √(within u * within v) =
    (√(within u * within v))⁻¹ * withinBoth u v + 0 by ring, h]
  rfl

end Hubert1985
