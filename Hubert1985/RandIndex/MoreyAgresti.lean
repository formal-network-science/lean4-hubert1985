module

public import Hubert1985.RandIndex.Chance

/-! # Section 2.2: the correction of Morey and Agresti

The value that Morey and Agresti (1984) assert for the expectation of `∑ n_{ij}²` (Eq. (6)), its
expectation under the null model (Eq. (7)), their difference, and the example of Table 3. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The right side of Eq. (6), `∑ n_{i.}² n_{.j}² / n²`. -/
noncomputable def moreyAgresti (u : S → ι) (v : S → κ) : ℝ :=
  ∑ i, ∑ j, (classSize u i : ℝ) ^ 2 * (classSize v j : ℝ) ^ 2 / (Fintype.card S : ℝ) ^ 2

omit [DecidableEq S] in
theorem moreyAgresti_eq (u : S → ι) (v : S → κ) :
    moreyAgresti u v = (∑ i, (classSize u i : ℝ) ^ 2) * (∑ j, (classSize v j : ℝ) ^ 2) /
      (Fintype.card S : ℝ) ^ 2 := by
  simp only [moreyAgresti, sum_mul_sum, sum_div]

/-- **Eq. (6)** (`eq6`): the right side of (6) takes the square of the expectation for the
expectation of the square: it is `∑ E(n_{ij})²`. -/
theorem equation6 (u : S → ι) (v : S → κ) :
    ∑ i, ∑ j, (nullMean u v fun u' v' => (cell u' v' i j : ℝ)) ^ 2 =
      ∑ i, ∑ j, (classSize u i : ℝ) ^ 2 * (classSize v j : ℝ) ^ 2 / (Fintype.card S : ℝ) ^ 2 := by
  simp only [cell_mean, div_pow, mul_pow]

/-- **Eq. (7)** (`eq7`): `E(∑ n_{ij}²) = ∑ n_{i.}² n_{.j}² / (n (n - 1)) + n² / (n - 1) - (∑ n_{i.}²
+ ∑ n_{.j}²) / (n - 1)`. -/
theorem equation7 (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) =
      ∑ i, ∑ j, (classSize u i : ℝ) ^ 2 * (classSize v j : ℝ) ^ 2 /
          ((Fintype.card S : ℝ) * (Fintype.card S - 1)) +
        (Fintype.card S : ℝ) ^ 2 / (Fintype.card S - 1) -
        (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2) / (Fintype.card S - 1) := by
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have h1 : (Fintype.card S : ℝ) ≠ 0 := by positivity
  have h2 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  rw [nullMean_congr u v (g := fun u' v' => 2 * withinBoth u' v' + Fintype.card S)
    fun u' v' _ _ => by rw [withinBoth_eq]; ring, nullMean_linear, equation2, within_eq, within_eq,
    numPairs_eq]
  simp only [← sum_div, ← sum_mul_sum]
  field_simp
  ring

/-- **Section 2.2** (`eq7-eq6`): the difference of (7) and (6) is
`(n² - ∑ n_{i.}²) (n² - ∑ n_{.j}²) / (n² (n - 1))`. -/
theorem equation7_sub_equation6 (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) - moreyAgresti u v =
      1 / ((Fintype.card S : ℝ) ^ 2 * (Fintype.card S - 1)) *
        (((Fintype.card S : ℝ) ^ 2 - ∑ i, (classSize u i : ℝ) ^ 2) *
          ((Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize v j : ℝ) ^ 2)) := by
  by_cases hn : 2 ≤ Fintype.card S
  · have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
    have h1 : (Fintype.card S : ℝ) ≠ 0 := by positivity
    have h2 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
    rw [equation7 hn, moreyAgresti_eq]
    simp only [← sum_div, ← sum_mul_sum]
    field_simp
    ring
  · have h0 := numPairs_eq_zero hn
    have hu : ∑ i, (classSize u i : ℝ) ^ 2 = (Fintype.card S : ℝ) ^ 2 := by
      have h1 : within u = 0 := le_antisymm (h0 ▸ within_le_numPairs u) (within_nonneg u)
      rw [within_eq] at h1
      rw [numPairs_eq] at h0
      linarith
    have hv : ∑ j, (classSize v j : ℝ) ^ 2 = (Fintype.card S : ℝ) ^ 2 := by
      have h1 : within v = 0 := le_antisymm (h0 ▸ within_le_numPairs v) (within_nonneg v)
      rw [within_eq] at h1
      rw [numPairs_eq] at h0
      linarith
    have hT : ∀ (u' : S → ι) (v' : S → κ),
        ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2 = (Fintype.card S : ℝ) := fun u' v' => by
      have h1 : withinBoth u' v' = 0 := le_antisymm
        ((withinBoth_le_left u' v').trans (h0 ▸ within_le_numPairs u')) (withinBoth_nonneg u' v')
      rw [withinBoth_eq] at h1
      linarith
    simp only [hT, nullMean_const, moreyAgresti_eq, hu, hv, sub_self, mul_zero]
    have h2 : Fintype.card S = 0 ∨ Fintype.card S = 1 := by omega
    rcases h2 with h2 | h2 <;> simp [h2]

omit [DecidableEq S] [Fintype κ] [DecidableEq κ] in
/-- `n² - ∑ n_{i.}²` is the number of ordered pairs of objects in different classes. -/
theorem sq_sub_sum_sq (u : S → ι) :
    (Fintype.card S : ℝ) ^ 2 - ∑ i, (classSize u i : ℝ) ^ 2 = 2 * (numPairs S - within u) := by
  rw [within_eq, numPairs_eq]; ring

omit [DecidableEq S] [Fintype κ] [DecidableEq κ] in
theorem sq_sub_sum_sq_nonneg (u : S → ι) :
    0 ≤ (Fintype.card S : ℝ) ^ 2 - ∑ i, (classSize u i : ℝ) ^ 2 := by
  rw [sq_sub_sum_sq]; linarith [within_le_numPairs u]

omit [DecidableEq S] [Fintype κ] [DecidableEq κ] in
/-- All pairs are within the classes of `U` exactly when `U` has one class. -/
theorem within_eq_numPairs_iff (u : S → ι) : within u = numPairs S ↔ ∀ x y, u x = u y := by
  rw [← card_filter_together_cast, numPairs, Nat.cast_inj,
    show (Fintype.card S).choose 2 = #(pairs S) by rw [pairs, card_powersetCard, card_univ],
    card_filter_eq_iff]
  constructor
  · intro h x y
    classical
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · exact h {x, y} (by simp [pairs, mem_powersetCard, card_pair hxy]) x (by simp) y (by simp)
  · intro h p _ x _ y _
    exact h x y

omit [DecidableEq S] [Fintype κ] [DecidableEq κ] in
theorem sq_sub_sum_sq_pos_iff (u : S → ι) :
    0 < (Fintype.card S : ℝ) ^ 2 - ∑ i, (classSize u i : ℝ) ^ 2 ↔ ∃ x y, u x ≠ u y := by
  rw [(sq_sub_sum_sq_nonneg u).lt_iff_ne', ne_eq, sq_sub_sum_sq, mul_eq_zero,
    or_iff_right two_ne_zero, sub_eq_zero, eq_comm, within_eq_numPairs_iff]
  push Not
  rfl

/-- **Section 2.2** (`eq7-eq6`): (7) is at least (6). -/
theorem equation6_le_equation7 (u : S → ι) (v : S → κ) :
    moreyAgresti u v ≤ nullMean u v fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2 := by
  rw [← sub_nonneg, equation7_sub_equation6]
  have h : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 * (Fintype.card S - 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card S) with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast h
      exact mul_nonneg (sq_nonneg _) (by linarith)
  exact mul_nonneg (div_nonneg zero_le_one h)
    (mul_nonneg (sq_sub_sum_sq_nonneg u) (sq_sub_sum_sq_nonneg v))

/-- **Section 2.2** (`eq7-eq6`): (7) is larger than (6), and hence the assertion (6) is false,
exactly when each of the two partitions has at least two classes. -/
theorem equation6_lt_equation7_iff (u : S → ι) (v : S → κ) :
    moreyAgresti u v < nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) ↔
      (∃ x y, u x ≠ u y) ∧ ∃ x y, v x ≠ v y := by
  by_cases hn : 2 ≤ Fintype.card S
  swap
  · have h1 : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h2 : ¬ ∃ x y, u x ≠ u y := fun ⟨x, y, h⟩ => h (congrArg u (Subsingleton.elim x y))
    have h3 : Fintype.card S = 0 ∨ Fintype.card S = 1 := by omega
    rw [← sub_pos, equation7_sub_equation6]
    simp only [h2, false_and, iff_false, not_lt]
    rcases h3 with h3 | h3 <;> simp [h3]
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have h : (0 : ℝ) < Fintype.card S - 1 := by linarith
  rw [← sub_pos, equation7_sub_equation6, mul_pos_iff_of_pos_left (by positivity),
    ← sq_sub_sum_sq_pos_iff, ← sq_sub_sum_sq_pos_iff]
  constructor
  · intro h'
    refine ⟨(sq_sub_sum_sq_nonneg u).lt_of_ne' fun h0 => ?_,
      (sq_sub_sum_sq_nonneg v).lt_of_ne' fun h0 => ?_⟩
    · rw [h0, zero_mul] at h'; exact lt_irrefl _ h'
    · rw [h0, mul_zero] at h'; exact lt_irrefl _ h'
  · rintro ⟨h1, h2⟩
    exact mul_pos h1 h2

/-- **Section 2.2** (`eq7-eq6`): the difference of (7) and (6) is not necessarily small: it is
`n - 1` when each object is a class of both partitions. -/
theorem equation7_sub_equation6_singletons (hn : 2 ≤ Fintype.card S) :
    nullMean (id : S → S) (id : S → S) (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) -
      moreyAgresti (id : S → S) (id : S → S) = Fintype.card S - 1 := by
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have h1 : (Fintype.card S : ℝ) ≠ 0 := by positivity
  have h2 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  have h3 : ∑ i, (classSize (id : S → S) i : ℝ) ^ 2 = Fintype.card S := by
    have : ∀ i : S, classSize (id : S → S) i = 1 := fun i => by simp [classSize, filter_eq']
    simp [this]
  rw [equation7_sub_equation6, h3]
  field_simp

/-! ### The underadjustment -/

/-- The expected value of Rand's index according to Morey and Agresti: (1) with the value (6) for
the expectation of `∑ n_{ij}²`. -/
noncomputable def moreyAgrestiRand (u : S → ι) (v : S → κ) : ℝ :=
  (numPairs S + moreyAgresti u v -
    1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2)) / numPairs S

/-- **Section 2.2** (`underadjustment`): the expected value of Rand's index exceeds that of Morey
and Agresti by the difference of (7) and (6), divided by `C(n, 2)`. -/
theorem nullMean_rand_sub_moreyAgrestiRand (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => agreements u' v' / numPairs S) - moreyAgrestiRand u v =
      (nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) - moreyAgresti u v) /
        numPairs S := by
  by_cases hn : 2 ≤ Fintype.card S
  swap
  · simp [numPairs_eq_zero hn, moreyAgrestiRand, nullMean_const]
  have hN := (numPairs_pos hn).ne'
  rw [nullMean_congr u v (g := fun u' v' =>
    (numPairs S)⁻¹ * (∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) +
      (numPairs S - 1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2)) /
        numPairs S) fun u' v' hu hv => by rw [equation1, hu, hv]; field_simp; ring,
    nullMean_linear, moreyAgrestiRand]
  field_simp; ring

/-- **Section 2.2** (`underadjustment`): the use of (6) underadjusts for chance. The expected value
that it subtracts is at most the expectation of Rand's index. -/
theorem moreyAgrestiRand_le (u : S → ι) (v : S → κ) :
    moreyAgrestiRand u v ≤ nullMean u v fun u' v' => agreements u' v' / numPairs S := by
  rw [← sub_nonneg, nullMean_rand_sub_moreyAgrestiRand]
  exact div_nonneg (sub_nonneg.mpr (equation6_le_equation7 u v)) numPairs_nonneg

/-- **Section 2.2** (`underadjustment`): the expected value of Morey and Agresti is the smaller one
exactly when each of the two partitions has at least two classes. -/
theorem moreyAgrestiRand_lt_iff (u : S → ι) (v : S → κ) :
    moreyAgrestiRand u v < (nullMean u v fun u' v' => agreements u' v' / numPairs S) ↔
      (∃ x y, u x ≠ u y) ∧ ∃ x y, v x ≠ v y := by
  by_cases hn : 2 ≤ Fintype.card S
  swap
  · have h1 : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h2 : ¬ ∃ x y, u x ≠ u y := fun ⟨x, y, h⟩ => h (congrArg u (Subsingleton.elim x y))
    rw [← sub_pos, nullMean_rand_sub_moreyAgrestiRand, numPairs_eq_zero hn, div_zero]
    simp only [h2, false_and, lt_self_iff_false]
  rw [← sub_pos, nullMean_rand_sub_moreyAgrestiRand, div_pos_iff_of_pos_right (numPairs_pos hn),
    sub_pos, equation6_lt_equation7_iff]

/-- **Section 2.2** (`underadjustment`): the index of Morey and Agresti is hence at least the
adjusted Rand index. -/
theorem adjustedRand_le_moreyAgresti (u : S → ι) (v : S → κ) :
    adjustedRand u v ≤ corrected (agreements u v / numPairs S) 1 (moreyAgrestiRand u v) := by
  have h1 := moreyAgrestiRand_le u v
  have h2 : ∀ (u' : S → ι) (v' : S → κ), (agreements u' v' : ℝ) / numPairs S ≤ 1 := fun u' v' =>
    div_le_one_of_le₀ (agreements_le_numPairs u' v') numPairs_nonneg
  have hmem : (u, v) ∈ nullModel u v := by simp [nullModel]
  have h3 : nullMean u v (fun u' v' => agreements u' v' / numPairs S) ≤ 1 :=
    expect_le ⟨_, hmem⟩ fun p _ => h2 p.1 p.2
  rcases h3.eq_or_lt with h | h
  · -- the expectation 1 is reached only when Rand's index is 1 for all the partitions
    have h4 : nullMean u v (fun u' v' => -1 * (agreements u' v' / numPairs S) + 1) = 0 := by
      rw [nullMean_linear, h]; norm_num
    have h5 : (agreements u v : ℝ) / numPairs S = 1 := by
      have := (expect_eq_zero_iff_of_nonneg (s := nullModel u v)
        (f := fun p => -1 * ((agreements p.1 p.2 : ℝ) / numPairs S) + 1)
        fun p _ => by linarith [h2 p.1 p.2]).mp h4 _ hmem
      linarith
    rw [← equation5, corrected, corrected, h, h5, sub_self, div_zero]
    exact div_nonneg (by linarith) (by linarith)
  replace h2 := h2 u v
  rw [← equation5, corrected, corrected, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-! ### Table 3 -/

/-- The partition `U` of Table 3, with the classes `A_1` and `A_2`. -/
def table3U : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

/-- The partition `V` of Table 3, with the classes `B_1`, `B_2` and `B_3`. -/
def table3V : Fin 6 → Fin 3 := ![0, 0, 1, 1, 1, 2]

/-- **Table 3** (`table3`): the contingency table and its margins. -/
theorem table3 : cell table3U table3V = ![![2, 1, 0], ![0, 2, 1]] ∧
    classSize table3U = ![3, 3] ∧ classSize table3V = ![2, 3, 1] := by decide

theorem table3_numPairs : numPairs (Fin 6) = 15 := by rw [numPairs]; norm_num [Nat.choose]

theorem table3_within :
    within table3U = 6 ∧ within table3V = 4 ∧ withinBoth table3U table3V = 2 := by
  rw [within, within, withinBoth, table3.1, table3.2.1, table3.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_succ, Nat.choose]

/-- **Table 3** (`table3`): Rand's index has the value `9/15` for Table 3. -/
theorem table3_rand : (agreements table3U table3V : ℝ) / numPairs (Fin 6) = 9 / 15 := by
  rw [equation1_choose, table3_numPairs, table3_within.1, table3_within.2.1, table3_within.2.2]
  norm_num

/-- **Table 3** (`table3`): the expected value of Rand's index according to Morey and Agresti is
`6/15`. -/
theorem table3_moreyAgrestiRand : moreyAgrestiRand table3U table3V = 6 / 15 := by
  rw [moreyAgrestiRand, moreyAgresti_eq, table3_numPairs, table3.2.1, table3.2.2]
  norm_num [Fin.sum_univ_succ]

/-- **Table 3** (`table3`): the adjusted measure according to Morey and Agresti is
`(9/15 - 6/15) / (1 - 6/15) = 1/3`. -/
theorem table3_moreyAgresti :
    corrected (agreements table3U table3V / numPairs (Fin 6)) 1 (moreyAgrestiRand table3U table3V) =
      1 / 3 := by
  rw [table3_rand, table3_moreyAgrestiRand, corrected]; norm_num

/-- **Table 3** (`table3`): the expected value of Rand's index calculated from (3) is
`(8 + 1/5) / 15`. -/
theorem table3_expected :
    nullMean table3U table3V (fun u' v' => agreements u' v' / numPairs (Fin 6)) =
      (8 + 1 / 5) / 15 := by
  rw [equation3 (by decide), table3_numPairs, table3_within.1, table3_within.2.1]
  norm_num

/-- **Table 3** (`table3`): the adjusted Rand index is
`(9/15 - (8 + 1/5) / 15) / (1 - (8 + 1/5) / 15) = 2/17`. -/
theorem table3_adjustedRand : adjustedRand table3U table3V = 2 / 17 := by
  rw [← equation5, table3_rand, table3_expected, corrected]; norm_num

/-- **Section 2.1** (`eq4-reversed`): for Table 3, the pairs of type (iii) alone, or of type (iv)
alone, with the minimum index 0 do not give the adjusted Rand index `2/17`: they give `1/6` and
`1/11`. -/
theorem table3_typeIII_typeIV :
    corrected (typeIII table3U table3V) 0
        (nullMean table3U table3V fun u' v' => (typeIII u' v' : ℝ)) = 1 / 6 ∧
      corrected (typeIV table3U table3V) 0
        (nullMean table3U table3V fun u' v' => (typeIV u' v' : ℝ)) = 1 / 11 := by
  rw [corrected_typeIII, corrected_typeIV, equation2, table3_numPairs, table3_within.1,
    table3_within.2.1, table3_within.2.2, corrected, corrected]
  norm_num

end Hubert1985
