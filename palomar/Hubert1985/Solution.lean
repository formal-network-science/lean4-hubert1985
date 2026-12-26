module

public import Hubert1985.MatrixComparison.Normalization
public import Hubert1985.MatrixComparison.Regression
public import Hubert1985.ObjectTriples.Normalization
public import Hubert1985.RandIndex.MoreyAgresti
public import Hubert1985.RandIndex.Probability
public import Hubert1985.RandIndex.RawIndices

/-! # Hubert, Arabie 1985: the proofs of the statements of record

Each theorem of `Hubert1985.Challenge`, word for word, with its proof from the library, whose entry
point this module is. The conventions are those of the Challenge. -/

public section

namespace Hubert1985Challenge

open Finset MeasureTheory ProbabilityTheory Hubert1985
open scoped BigOperators Nat

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ### Section 2: measures of partition correspondence -/

omit [DecidableEq S] in
/-- **Table 2** and Eq. (1): the numbers of object pairs of the four types, of agreements and of
disagreements. -/
theorem table2 (u : S → ι) (v : S → κ) :
    (typeI u v : ℝ) = 1 / 2 * ∑ i, ∑ j, (cell u v i j : ℝ) * (cell u v i j - 1) ∧
    (typeII u v : ℝ) = 1 / 2 * ((Fintype.card S : ℝ) ^ 2 + ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 -
      (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2)) ∧
    (typeIII u v : ℝ) =
      1 / 2 * (∑ j, (classSize v j : ℝ) ^ 2 - ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2) ∧
    (typeIV u v : ℝ) =
      1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 - ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2) ∧
    (agreements u v : ℝ) = numPairs S + ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 -
      1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2) ∧
    (agreements u v : ℝ) = numPairs S + 2 * withinBoth u v - (within u + within v) ∧
    (disagreements u v : ℝ) = 1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 +
      ∑ j, (classSize v j : ℝ) ^ 2) - ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 :=
  ⟨table2_typeI u v, table2_typeII u v, table2_typeIII u v, table2_typeIV u v, equation1 u v,
    equation1_choose u v, table2_disagreements u v⟩

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
/-- Section 2: Rand's index `A / C(n, 2)` is the probability that the two partitions agree on a pair
of objects picked at random. -/
theorem rand_eq_probability (u : S → ι) (v : S → κ) :
    (uniformOn (pairs S : Set (Finset S))).real {p | Together u p ↔ Together v p} =
      agreements u v / numPairs S :=
  Hubert1985.rand_eq_probability u v

/-! ### Section 2.1: corrections for chance -/

/-- **Eq. (2)**: the expected number of object pairs of type (i). -/
theorem equation2 (u : S → ι) (v : S → κ) :
    nullMean u v withinBoth = within u * within v / numPairs S :=
  Hubert1985.equation2 u v

/-- Section 2.1: the expected number of objects in a cell, and the expected number of object pairs
of type (i) in a cell. -/
theorem cell_means (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    nullMean u v (fun u' v' => (cell u' v' i j : ℝ)) =
        classSize u i * classSize v j / Fintype.card S ∧
      nullMean u v (fun u' v' => ((cell u' v' i j).choose 2 : ℝ)) =
        ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2 :=
  ⟨cell_mean u v i j, equation2_cell u v i j⟩

/-- **Eq. (3)**: the expectation of Rand's index. -/
theorem equation3 (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => agreements u' v' / numPairs S) =
      1 + 2 * (within u * within v) / numPairs S ^ 2 - (within u + within v) / numPairs S :=
  Hubert1985.equation3 hn u v

/-- **Eq. (5)**: the adjusted Rand index is Rand's index in the form (4), with the maximum index 1.
It is bounded above by 1, and its expectation is 0. When both partitions have one class only, or
both have classes of one object only, (5) is `0 / 0`, which is 0 in Lean. -/
theorem equation5 (u : S → ι) (v : S → κ) :
    corrected (agreements u v / numPairs S) 1
        (nullMean u v fun u' v' => agreements u' v' / numPairs S) = adjustedRand u v ∧
      adjustedRand u v ≤ 1 ∧ nullMean u v adjustedRand = 0 :=
  ⟨Hubert1985.equation5 u v, adjustedRand_le_one u v, nullMean_adjustedRand u v⟩

/-- Section 2.1: with a raw index based on the pairs of types (iii) and (iv), and the minimum index
0 in place of the maximum, the form (4) is (5) for `D`, the pairs of both types. For the pairs of
type (iii) alone, or of type (iv) alone, the bound `∑ C(n_{.j}, 2)`, or `∑ C(n_{i.}, 2)`, takes the
place of the mean of the two. -/
theorem corrected_reversed (u : S → ι) (v : S → κ) :
    corrected (disagreements u v) 0 (nullMean u v fun u' v' => (disagreements u' v' : ℝ)) =
        adjustedRand u v ∧
      corrected (typeIII u v) 0 (nullMean u v fun u' v' => (typeIII u' v' : ℝ)) =
        corrected (withinBoth u v) (within v) (nullMean u v withinBoth) ∧
      corrected (typeIV u v) 0 (nullMean u v fun u' v' => (typeIV u' v' : ℝ)) =
        corrected (withinBoth u v) (within u) (nullMean u v withinBoth) :=
  ⟨corrected_disagreements u v, corrected_typeIII u v, corrected_typeIV u v⟩

/-! ### Section 2.2: the correction of Morey and Agresti -/

/-- **Eq. (7)**: the expectation of `∑ n_{ij}²`. -/
theorem equation7 (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) =
      ∑ i, ∑ j, (classSize u i : ℝ) ^ 2 * (classSize v j : ℝ) ^ 2 /
          ((Fintype.card S : ℝ) * (Fintype.card S - 1)) +
        (Fintype.card S : ℝ) ^ 2 / (Fintype.card S - 1) -
        (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2) / (Fintype.card S - 1) :=
  Hubert1985.equation7 hn u v

/-- Section 2.2: the value (6) of Morey and Agresti for this expectation is less than (7), exactly
when each partition has at least two classes, and the difference. -/
theorem equation7_sub_equation6 (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) -
        ∑ i, ∑ j, (classSize u i : ℝ) ^ 2 * (classSize v j : ℝ) ^ 2 / (Fintype.card S : ℝ) ^ 2 =
      1 / ((Fintype.card S : ℝ) ^ 2 * (Fintype.card S - 1)) *
        (((Fintype.card S : ℝ) ^ 2 - ∑ i, (classSize u i : ℝ) ^ 2) *
          ((Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize v j : ℝ) ^ 2)) ∧
    (∑ i, ∑ j, (classSize u i : ℝ) ^ 2 * (classSize v j : ℝ) ^ 2 / (Fintype.card S : ℝ) ^ 2 <
        nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) ↔
      (∃ x y, u x ≠ u y) ∧ ∃ x y, v x ≠ v y) :=
  ⟨Hubert1985.equation7_sub_equation6 u v, equation6_lt_equation7_iff u v⟩

/-- **Table 3**: for the example of Rand (1971): Rand's index; its expected value according to Morey
and Agresti, which is Eq. (1) with (6) for `∑ n_{ij}²`, and their adjusted measure; its expectation
from (3), and the adjusted Rand index; and the corrected indices for the pairs of type (iii) alone
and of type (iv) alone (Section 2.1). -/
theorem table3 :
    cell (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3) =
        ![![2, 1, 0], ![0, 2, 1]] ∧
      (agreements (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3) : ℝ) /
        numPairs (Fin 6) = 9 / 15 ∧
      (numPairs (Fin 6) + ∑ i, ∑ j, (classSize (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) i : ℝ) ^ 2 *
            (classSize (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3) j : ℝ) ^ 2 /
              (Fintype.card (Fin 6) : ℝ) ^ 2 -
          1 / 2 * (∑ i, (classSize (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) i : ℝ) ^ 2 +
            ∑ j, (classSize (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3) j : ℝ) ^ 2)) /
        numPairs (Fin 6) = 6 / 15 ∧
      corrected (9 / 15) 1 (6 / 15) = 1 / 3 ∧
      nullMean (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3)
        (fun u' v' => agreements u' v' / numPairs (Fin 6)) = (8 + 1 / 5) / 15 ∧
      adjustedRand (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3) =
        2 / 17 ∧
      corrected (typeIII (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2)
          (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3)) 0
        (nullMean (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3)
          fun u' v' => (typeIII u' v' : ℝ)) = 1 / 6 ∧
      corrected (typeIV (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2)
          (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3)) 0
        (nullMean (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) (![0, 0, 1, 1, 1, 2] : Fin 6 → Fin 3)
          fun u' v' => (typeIV u' v' : ℝ)) = 1 / 11 :=
  ⟨Hubert1985.table3.1, table3_rand, table3_moreyAgrestiRand, by rw [corrected]; norm_num,
    table3_expected, table3_adjustedRand, table3_typeIII_typeIV⟩

/-! ### Section 3: comparing two proximity matrices -/

/-- **Eqs. (8) and (9)**: for the 0-1 matrices of Table 4, the cross product counts the ordered
object pairs of type (i). -/
theorem equation9 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u same) (proximity w same) ψ =
        #{x ∈ (univ : Finset S).offDiag | u x.1 = u x.2 ∧ (w ∘ ψ) x.1 = (w ∘ ψ) x.2} ∧
      crossProduct (proximity u same) (proximity w same) ψ =
        ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) :=
  ⟨crossProduct_same_eq_card u w ψ, Hubert1985.equation9 u w ψ⟩

/-- Section 3.0.2: the regression coefficient `b_QP`, in the prediction of the off-diagonal entries
of `Q` from those of `P` by least squares. The entries of `P` are not all equal. -/
theorem regression_bQP (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S) (h0 : within u ≠ 0)
    (h1 : within u ≠ numPairs S) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (univ : Finset S).offDiag (fun x => proximity u same x.1 x.2)
      (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) a b) ↔
        b = (withinBoth u (w ∘ ψ₀) - within u * within (w ∘ ψ₀) / numPairs S) /
          (within u * (1 - within u / numPairs S)) :=
  Hubert1985.regression_bQP u w ψ₀ h0 h1 b

/-- **Eq. (10)**: the cross product of the weighted matrices of Table 5. -/
theorem equation10 (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ i, ∑ i', ∑ j, ∑ j', (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i' j' * p i i' * q j j' -
        ∑ i, ∑ j, cell u (w ∘ ψ) i j * p i i * q j j :=
  Hubert1985.equation10 u w p q ψ

/-- **Eqs. (14) and (15)**: with the weights `p̄_{ii} = 1 / n_{i.}` and `q̄_{jj'} = 1 / n_{.j}` for
`j ≠ j'`, the index is a linear transformation of the chi-square statistic. -/
theorem equation15 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hw : Function.Surjective w) :
    chiSquare u (w ∘ ψ) = -(Fintype.card S : ℝ) *
        crossProduct (proximity u fun i i' => if i = i' then 1 / (classSize u i : ℝ) else 0)
          (proximity w fun j j' => if j = j' then 0 else 1 / (classSize w j : ℝ)) ψ +
      Fintype.card S * (Fintype.card κ - 1) :=
  Hubert1985.equation15 u w ψ hw

/-- **Eqs. (16) and (17)**: with the weights `p̄_{ii} = 1 / n_{i.}` and `q̄_{jj'} = 1` for `j ≠ j'`,
the index is a linear transformation of the Goodman-Kruskal statistic `τ_b`. -/
theorem equation17 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hw : ∃ x y, w x ≠ w y) :
    tauB u (w ∘ ψ) = -(Fintype.card S : ℝ) /
        ((Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize w j : ℝ) ^ 2) *
          crossProduct (proximity u fun i i' => if i = i' then 1 / (classSize u i : ℝ) else 0)
            (proximity w fun j j' => if j = j' then 0 else 1) ψ + 1 :=
  Hubert1985.equation17 u w ψ hw

/-- Section 3.2: the table that a random permutation induces has the generalized hypergeometric
distribution. -/
theorem table_law (u : S → ι) (w : S → κ) (t : ι → κ → ℕ)
    (hrow : ∀ i, ∑ j, t i j = classSize u i) (hcol : ∀ j, ∑ i, t i j = classSize w j) :
    (𝔼 ψ : Equiv.Perm S, if cell u (w ∘ ψ) = t then (1 : ℝ) else 0) =
      (∏ i, ((classSize u i)! : ℝ)) * (∏ j, ((classSize w j)! : ℝ)) /
        ((Fintype.card S)! * ∏ i, ∏ j, ((t i j)! : ℝ)) :=
  Hubert1985.table_law u w t hrow hcol

/-- Section 3.2: the null model of Section 2 and the random permutations give each function of the
table the same mean. -/
theorem nullMean_eq_expect_perm (u : S → ι) (w : S → κ) (F : (ι → κ → ℕ) → ℝ) :
    nullMean u w (fun u' v' => F (cell u' v')) = 𝔼 ψ : Equiv.Perm S, F (cell u (w ∘ ψ)) :=
  Hubert1985.nullMean_eq_expect_perm u w F

/-- Section 3.3: the expectation of the cross product of the weighted matrices. -/
theorem expect_crossProduct (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) :
    𝔼 ψ : Equiv.Perm S, crossProduct (proximity u p) (proximity w q) ψ =
      1 / ((Fintype.card S : ℝ) * (Fintype.card S - 1)) *
        (∑ i, ∑ i', (classSize u i : ℝ) * classSize u i' * p i i' - ∑ i, classSize u i * p i i) *
        (∑ j, ∑ j', (classSize w j : ℝ) * classSize w j' * q j j' -
          ∑ j, classSize w j * q j j) :=
  Hubert1985.expect_crossProduct u w p q

/-- Section 3.1: the expectation of the index (12) is `R C`, for the `R` classes of `U` and the `C`
classes of `V`. Every class has at least two objects: otherwise a term of (12) is a quotient by 0.
-/
theorem expect_equation12 (u : S → ι) (w : S → κ) (hu : ∀ i, 2 ≤ classSize u i)
    (hw : ∀ j, 2 ≤ classSize w j) :
    𝔼 ψ : Equiv.Perm S, ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) /
        ((classSize u i : ℝ) * (classSize u i - 1) * (classSize w j * (classSize w j - 1)) /
          ((Fintype.card S : ℝ) * (Fintype.card S - 1))) = Fintype.card ι * Fintype.card κ := by
  have h := expect_relativeIndex u w hu hw
  simp only [relativeIndex, classSize_comp] at h
  exact h

/-- Section 3.3: the expectation of the chi-square statistic. -/
theorem expect_chiSquare (u : S → ι) (w : S → κ)
    (hu : Function.Surjective u) (hw : Function.Surjective w) :
    𝔼 ψ : Equiv.Perm S, chiSquare u (w ∘ ψ) =
      Fintype.card S * ((Fintype.card ι : ℝ) - 1) * (Fintype.card κ - 1) /
        (Fintype.card S - 1) :=
  Hubert1985.expect_chiSquare u w hu hw

/-- Section 3.3: the expectation of the Goodman-Kruskal statistic `τ_b`. -/
theorem expect_tauB (u : S → ι) (w : S → κ) (hu : Function.Surjective u) (hw : ∃ x y, w x ≠ w y) :
    𝔼 ψ : Equiv.Perm S, tauB u (w ∘ ψ) = ((Fintype.card ι : ℝ) - 1) / (Fintype.card S - 1) :=
  Hubert1985.expect_tauB u w hu hw

/-! ### Section 4: comparison measures based on object triples -/

/-- **Eqs. (18) and (19)**: the difference between the numbers of concordant and discordant triples,
as a cross product of three-argument functions and from the contingency table. -/
theorem equation19 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ =
        tripleProduct (proximity u same) (proximity w same) ψ ∧
      (con (proximity u same) (proximity w same) ψ : ℝ) -
          dis (proximity u same) (proximity w same) ψ =
        2 * (((Fintype.card S : ℝ) - 1) *
            ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) -
          ∑ i, ∑ j, ((classSize u i : ℝ) - 1) * (classSize w j - 1) * cell u (w ∘ ψ) i j) :=
  ⟨con_sub_dis _ _ ψ, Hubert1985.equation19 u w ψ⟩

/-- **Eq. (20)**: the form of (19) that compares with the numerator of the adjusted Rand index, Eq.
(21). -/
theorem equation20 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ =
      4 * ((Fintype.card S : ℝ) - 1) * ∑ i, ∑ j, (((cell u (w ∘ ψ) i j).choose 2 : ℝ) -
        ((classSize u i).choose 2 : ℝ) * (classSize w j).choose 2 / (Fintype.card S).choose 2 *
          (cell u (w ∘ ψ) i j / ((classSize u i : ℝ) * classSize w j / Fintype.card S))) :=
  Hubert1985.equation20 u w ψ

/-- Section 4.1: `Con - Dis` has the expectation 0, for all proximity matrices `P` and `Q`. -/
theorem expect_con_sub_dis (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) = 0 :=
  Hubert1985.expect_con_sub_dis P Q

/-- Section 4.2: the bounds (i) to (iv) on `Con - Dis`. Each of (i), (iii) and (iv) is at least
(ii), which is at least `|Con - Dis|`. -/
theorem bounds (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    |(con P Q ψ : ℝ) - dis P Q ψ| ≤ (con P Q ψ : ℝ) + dis P Q ψ ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤
        (Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2) ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤ ∑ t ∈ triples S, |order P t| ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤ ∑ t ∈ triples S, |order Q t| :=
  ⟨abs_con_sub_dis_le P Q ψ, (con_add_dis_le P Q ψ).2.2, (con_add_dis_le P Q ψ).1,
    (con_add_dis_le P Q ψ).2.1⟩

/-- Section 4.2: the values of the bounds (ii) and (iii), from the contingency table; (iv) is (iii)
for the partition `V`. -/
theorem bounds_ii_iii (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    ∑ t ∈ triples S, |order (proximity u same) t * order (proximity w same) (mapTriple ψ t)| =
        (con (proximity u same) (proximity w same) ψ : ℝ) +
          dis (proximity u same) (proximity w same) ψ ∧
      (con (proximity u same) (proximity w same) ψ : ℝ) +
          dis (proximity u same) (proximity w same) ψ =
        2 * (∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) *
            (Fintype.card S - classSize u i - classSize w j + cell u (w ∘ ψ) i j) +
          ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (classSize u i - cell u (w ∘ ψ) i j) *
            (classSize w j - cell u (w ∘ ψ) i j)) ∧
      ∑ t ∈ triples S, |order (proximity u same) t| =
        2 * ∑ i, (classSize u i : ℝ) * (classSize u i - 1) * (Fintype.card S - classSize u i) :=
  ⟨bound_ii _ _ ψ, con_add_dis u w ψ, bound_iii u⟩

/-- Section 4.2: the indices with the bounds (i) to (iv) are between -1 and 1. -/
theorem abs_index_le_one (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    |((con P Q ψ : ℝ) - dis P Q ψ) /
        ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2))| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / ((con P Q ψ : ℝ) + dis P Q ψ)| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / (∑ t ∈ triples S, |order P t|)| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / (∑ t ∈ triples S, |order Q t|)| ≤ 1 :=
  ⟨(Hubert1985.abs_index_le_one P Q ψ).1, (Hubert1985.abs_index_le_one P Q ψ).2.1,
    (Hubert1985.abs_index_le_one P Q ψ).2.2.1, (Hubert1985.abs_index_le_one P Q ψ).2.2.2.1⟩

/-- Section 4.2: the indices are differences between the probability of a concordant and that of a
discordant triple, for a triple of distinct objects picked at random: (i) without a condition; (ii)
conditional on the triple being concordant or discordant; (iii) and (iv) conditional on a triple
that is untied in `U`, and in `V`. -/
theorem index_eq_probability [MeasurableSpace S] [MeasurableSingletonClass S] (P Q : S → S → ℝ)
    (ψ : Equiv.Perm S) :
    ((con P Q ψ : ℝ) - dis P Q ψ) /
          ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) =
        (uniformOn (triples S : Set (S × S × S))).real
            {t | order P t * order Q (mapTriple ψ t) = 1} -
          (uniformOn (triples S : Set (S × S × S))).real
            {t | order P t * order Q (mapTriple ψ t) = -1} ∧
      ((con P Q ψ : ℝ) - dis P Q ψ) / ((con P Q ψ : ℝ) + dis P Q ψ) =
        ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t * order Q (mapTriple ψ t) = 1 ∨
            order P t * order Q (mapTriple ψ t) = -1}]).real
            {t | order P t * order Q (mapTriple ψ t) = 1} -
          ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t * order Q (mapTriple ψ t) = 1 ∨
            order P t * order Q (mapTriple ψ t) = -1}]).real
            {t | order P t * order Q (mapTriple ψ t) = -1} ∧
      ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| =
        ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t ≠ 0}]).real
            {t | order P t * order Q (mapTriple ψ t) = 1} -
          ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t ≠ 0}]).real
            {t | order P t * order Q (mapTriple ψ t) = -1} ∧
      ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order Q t| =
        ((uniformOn (triples S : Set (S × S × S)))[|{t | order Q (mapTriple ψ t) ≠ 0}]).real
            {t | order P t * order Q (mapTriple ψ t) = 1} -
          ((uniformOn (triples S : Set (S × S × S)))[|{t | order Q (mapTriple ψ t) ≠ 0}]).real
            {t | order P t * order Q (mapTriple ψ t) = -1} := by
  rw [(probability_i P Q ψ).1, (probability_i P Q ψ).2, (probability_ii P Q ψ).1,
    (probability_ii P Q ψ).2, (probability_iii P Q ψ).1, (probability_iii P Q ψ).2,
    (probability_iv P Q ψ).1, (probability_iv P Q ψ).2]
  simp only [sub_div, and_self]

/-- Section 4.2: the index based on (iii) is the regression coefficient in predicting the order
information of `Q` from that of `P`. Some triple is untied in `P`. -/
theorem regression_iii (P Q : S → S → ℝ) (ψ : Equiv.Perm S)
    (hP : ∑ t ∈ triples S, |order P t| ≠ 0) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (triples S) (order P) (fun t => order Q (mapTriple ψ t)) a b) ↔
      b = ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| :=
  Hubert1985.regression_iii P Q ψ hP b

omit [Fintype ι] [Fintype κ] in
/-- Section 4.2: with the bound (i), the index is less than 1 for all pairs of partitions. -/
theorem index_i_lt_one (hn : 3 ≤ Fintype.card S) (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    ((con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ) /
      ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) < 1 :=
  Hubert1985.index_i_lt_one hn u w ψ

/-- Section 4.2: the indices with the bounds (i), (iii) and (iv) have the expectation 0. -/
theorem expect_index (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) /
        ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) = 0 ∧
      𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| = 0 ∧
      𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order Q t| = 0 :=
  ⟨(Hubert1985.expect_index P Q).1, (Hubert1985.expect_index P Q).2.1,
    (Hubert1985.expect_index P Q).2.2.1⟩

/-- Section 4.2: the index with the bound (ii) is not corrected for chance. For three objects and
the class sizes `(2, 1)` in both partitions, its expectation is `-1/3`, and for four objects its
expectation depends on the class sizes. -/
theorem expect_index_ii :
    (𝔼 ψ : Equiv.Perm (Fin 3),
      ((con (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ : ℝ) -
          dis (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ) /
        ((con (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ : ℝ) +
          dis (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ)) = -1 / 3 ∧
      ¬ ∃ c : ℝ, ∀ u w : Fin 4 → Fin 2, 𝔼 ψ : Equiv.Perm (Fin 4),
        ((con (proximity u same) (proximity w same) ψ : ℝ) -
            dis (proximity u same) (proximity w same) ψ) /
          ((con (proximity u same) (proximity w same) ψ : ℝ) +
            dis (proximity u same) (proximity w same) ψ) = c :=
  ⟨Hubert1985.expect_index_ii, index_ii_not_corrected⟩

end Hubert1985Challenge
