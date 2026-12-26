module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.UniformOn

/-! # Hubert, Arabie 1985: the statements of record

L. Hubert, P. Arabie, *Comparing partitions*, Journal of Classification 2 (1985), 193-218,
<https://doi.org/10.1007/BF01908075>.

## Conventions

- `S` is the finite set of the `n` objects. A partition of `S` is the map that gives each object its
  class. A class may be empty; a statement that needs nonempty classes, or classes of at least two
  objects, says so.
- `n_{ij}` is `cell u v i j`, `n_{i.}` is `classSize u i` and `n_{.j}` is `classSize v j`. In the
  informal statements below, `N = C(n, 2)` is `numPairs S`, `T = ∑ C(n_{ij}, 2)` is
  `withinBoth u v`, `T_U = ∑ C(n_{i.}, 2)` is `within u` and `T_V = ∑ C(n_{.j}, 2)` is `within v`.
- `E` is the expectation under the null model: the two partitions are picked at random, all pairs
  with the given class sizes being equally likely (`nullMean`). In Sections 3 and 4, it is the
  average over the permutations `ψ` of the objects; `table_law` and
  `nullMean_eq_expect_perm` connect the two.
- In Sections 3 and 4 the rows of the matrix `Q` have the class labels `w`, and the permutation `ψ`
  matches the rows of `P` to those of `Q`, so that the partition `V` is `w ∘ ψ`.
- Division by zero is zero, as in Lean.

## Statements

- `table2`: Table 2 and Eq. (1): the numbers of object pairs of the types (i) to (iv), of agreements
  `A` and of disagreements `D`, from the contingency table.
- `rand_eq_probability`: Rand's index is the probability of an agreement, for a pair of objects
  picked at random.
- `equation2`: Eq. (2): `E(T) = T_U T_V / N`.
- `cell_means`: `E(n_{ij}) = n_{i.} n_{.j} / n` and
  `E(C(n_{ij}, 2)) = C(n_{i.}, 2) C(n_{.j}, 2) / N`.
- `equation3`: Eq. (3): `E(A / N) = 1 + 2 T_U T_V / N² - (T_U + T_V) / N`.
- `equation5`: Eq. (5): the adjusted Rand index is Rand's index corrected for chance in the form
  (4); it is at most 1 and its expectation is 0.
- `corrected_reversed`: Section 2.1: the disagreements, the pairs of types (iii) and (iv), give (5)
  again with the minimum 0. The pairs of one of these types alone give (5) with `T_V`, or `T_U`, in
  place of `(T_U + T_V) / 2`. The paper says "type (iii) or (iv)"; Table 3 is an example where they
  differ from (5).
- `equation7`: Eq. (7): the expectation of `∑ n_{ij}²`.
- `equation7_sub_equation6`: Section 2.2: Morey and Agresti's value (6) is less than (7) exactly
  when both partitions have at least two classes, and the difference is
  `(n² - ∑ n_{i.}²) (n² - ∑ n_{.j}²) / (n² (n - 1))`.
- `table3`: Table 3: the example of Rand (1971), with Rand's index `9/15`, the measure `1/3` of
  Morey and Agresti, the expectation `8.2/15` and the adjusted Rand index `2/17`; the pairs of type
  (iii) alone, or (iv) alone, give `1/6` and `1/11`.
- `equation9`: Eqs. (8) and (9): the cross product of the 0-1 matrices is the number of ordered
  object pairs of type (i), `∑ n_{ij} (n_{ij} - 1)`.
- `regression_bQP`: Section 3.0.2: the regression coefficient
  `b_QP = (T - T_U T_V / N) / (T_U (1 - T_U / N))`.
- `equation10`: Eq. (10): the cross product of the weighted matrices, from the contingency table.
- `equation15`: Eq. (15): `χ² = -n Γ + n (C - 1)` for the weights of (14).
- `equation17`: Eq. (17): `τ_b = (-n / (n² - ∑ n_{.j}²)) Γ + 1` for the weights of (16).
- `table_law`: Section 3.2: the hypergeometric probability of each table, for a random permutation.
- `nullMean_eq_expect_perm`: Section 3.2: two random partitions with the given class sizes give the
  same distribution of the table.
- `expect_crossProduct`: Section 3.3: the expectation of the cross product `Γ(ψ)`.
- `expect_equation12`: Section 3.1: the expectation of (12) is `R C`, when every class has at least
  two objects.
- `expect_chiSquare`: Section 3.3: `E(χ²) = n (R - 1) (C - 1) / (n - 1)`.
- `expect_tauB`: Section 3.3: `E(τ_b) = (R - 1) / (n - 1)`.
- `equation19`: Eqs. (18) and (19): `Con - Dis`, for concordant and discordant object triples, from
  the table.
- `equation20`: Eq. (20): the form of (19) that compares with the adjusted Rand index.
- `expect_con_sub_dis`: Section 4.1: `E(Con - Dis) = 0`.
- `bounds`: Section 4.2: (i) `n (n - 1) (n - 2)`, (ii) `Con + Dis`, (iii) `∑ |p̃_{rst}|` and (iv)
  `∑ |q̃_{rst}|` are bounds on `|Con - Dis|`.
- `bounds_ii_iii`: Section 4.2: the values of the bounds (ii) and (iii), from the table.
- `abs_index_le_one`: Section 4.2: the indices with the bounds (i) to (iv) are between -1 and 1.
- `index_eq_probability`: Section 4.2: the indices are differences of (conditional) probabilities of
  a concordant and of a discordant triple.
- `regression_iii`: Section 4.2: `(Con - Dis) / ∑ |p̃_{rst}|` is a regression coefficient.
- `index_i_lt_one`: Section 4.2: `(Con - Dis) / (n (n - 1) (n - 2))` never attains 1, for all
  partitions of `n ≥ 3` objects.
- `expect_index`: Section 4.2: the indices with the bounds (i), (iii) and (iv) are corrected for
  chance.
- `expect_index_ii`: Section 4.2: the index `(Con - Dis) / (Con + Dis)`, with the bound (ii), is not
  corrected for chance: its expectation is neither 0 nor constant. This corrects the paper.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Hubert1985

open Finset
open scoped BigOperators

/-! ### Two partitions and their contingency table (Section 2)

A partition of the finite set `S` of objects into classes labelled by `ι` is the map `u : S → ι`
that gives each object its class: `u_i = {x | u x = i}`. -/

section Tables

variable {S ι κ : Type*} [Fintype S] [DecidableEq ι] [DecidableEq κ]

/-- The number of objects in the class `i`: the row sum `n_{i.}` for the partition `U`, the column
sum `n_{.j}` for `V`. -/
def classSize (u : S → ι) (i : ι) : ℕ := #{x | u x = i}

/-- `n_{ij}`: the number of objects common to the class `i` of `U` and the class `j` of `V`. -/
def cell (u : S → ι) (v : S → κ) (i : ι) (j : κ) : ℕ := #{x | u x = i ∧ v x = j}

variable (S) in
/-- The `C(n, 2)` pairs of distinct objects, without order. -/
def pairs : Finset (Finset S) := powersetCard 2 univ

/-- The objects of the pair `p` are placed in the same class. -/
def Together (u : S → ι) (p : Finset S) : Prop := ∀ x ∈ p, ∀ y ∈ p, u x = u y

instance (u : S → ι) : DecidablePred (Together u) := fun p =>
  inferInstanceAs (Decidable (∀ x ∈ p, ∀ y ∈ p, u x = u y))

/-- The number of object pairs of type (i): in the same class in `U` and in the same class in `V`.
-/
def typeI (u : S → ι) (v : S → κ) : ℕ := #{p ∈ pairs S | Together u p ∧ Together v p}

/-- The number of object pairs of type (ii): in different classes in `U` and in `V`. -/
def typeII (u : S → ι) (v : S → κ) : ℕ := #{p ∈ pairs S | ¬ Together u p ∧ ¬ Together v p}

/-- The number of object pairs of type (iii): in different classes in `U` and in the same class in
`V`. -/
def typeIII (u : S → ι) (v : S → κ) : ℕ := #{p ∈ pairs S | ¬ Together u p ∧ Together v p}

/-- The number of object pairs of type (iv): in the same class in `U` and in different classes in
`V`. -/
def typeIV (u : S → ι) (v : S → κ) : ℕ := #{p ∈ pairs S | Together u p ∧ ¬ Together v p}

/-- `A`: the number of agreements, the pairs of types (i) and (ii). -/
def agreements (u : S → ι) (v : S → κ) : ℕ := typeI u v + typeII u v

/-- `D`: the number of disagreements, the pairs of types (iii) and (iv). -/
def disagreements (u : S → ι) (v : S → κ) : ℕ := typeIII u v + typeIV u v

variable (S) in
/-- `C(n, 2)`, for the number `n` of objects. -/
def numPairs : ℝ := ((Fintype.card S).choose 2 : ℝ)

variable [Fintype ι] [Fintype κ]

/-- `∑_i C(n_{i.}, 2)`. -/
def within (u : S → ι) : ℝ := ∑ i, ((classSize u i).choose 2 : ℝ)

/-- `∑_{i,j} C(n_{ij}, 2)`. -/
def withinBoth (u : S → ι) (v : S → κ) : ℝ := ∑ i, ∑ j, ((cell u v i j).choose 2 : ℝ)

end Tables

/-! ### Corrections for chance (Section 2.1) -/

section Chance

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The null model: the pairs of partitions whose classes have the sizes of those of `U` and of `V`,
all equally likely. -/
def nullModel (u : S → ι) (v : S → κ) : Finset ((S → ι) × (S → κ)) :=
  {p | classSize p.1 = classSize u ∧ classSize p.2 = classSize v}

/-- The expectation `E(f)`, under the null model, of a function `f` of two partitions. -/
noncomputable def nullMean (u : S → ι) (v : S → κ) (f : (S → ι) → (S → κ) → ℝ) : ℝ :=
  𝔼 p ∈ nullModel u v, f p.1 p.2

/-- Eq. (4), the general form of an index corrected for chance:
`(Index - Expected Index) / (Maximum Index - Expected Index)`. -/
noncomputable def corrected (index maximum expected : ℝ) : ℝ :=
  (index - expected) / (maximum - expected)

/-- Eq. (5), the corrected (or adjusted) Rand index. -/
noncomputable def adjustedRand (u : S → ι) (v : S → κ) : ℝ :=
  (withinBoth u v - within u * within v / numPairs S) /
    ((within u + within v) / 2 - within u * within v / numPairs S)

end Chance

/-! ### Comparing two proximity matrices (Section 3) -/

section Matrices

variable {S ι κ : Type*} [Fintype S] [DecidableEq S]

/-- The matrix of Table 5: `0` on the main diagonal, and the weight `w i i'` for two distinct
objects in the classes `i` and `i'`. -/
def proximity (u : S → ι) (w : ι → ι → ℝ) (r s : S) : ℝ := if r = s then 0 else w (u r) (u s)

/-- The weights of Table 4: `1` within a class and `0` between two classes. -/
def same [DecidableEq ι] (i i' : ι) : ℝ := if i = i' then 1 else 0

/-- Eq. (8): `Γ(ψ) = ∑_{r,s} p_{rs} q_{ψ(r)ψ(s)}`, where the permutation `ψ` matches the rows of `P`
to those of `Q`. -/
def crossProduct (P Q : S → S → ℝ) (ψ : Equiv.Perm S) : ℝ := ∑ r, ∑ s, P r s * Q (ψ r) (ψ s)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The chi-square statistic of the contingency table: `∑ (observed - expected)² / expected`, where
the expected number in the cell `(i, j)` is `n_{i.} n_{.j} / n`. -/
noncomputable def chiSquare (u : S → ι) (v : S → κ) : ℝ :=
  ∑ i, ∑ j, ((cell u v i j : ℝ) - classSize u i * classSize v j / Fintype.card S) ^ 2 /
    (classSize u i * classSize v j / Fintype.card S)

/-- The Goodman-Kruskal statistic `τ_b` of the contingency table. -/
noncomputable def tauB (u : S → ι) (v : S → κ) : ℝ :=
  (Fintype.card S * ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 / classSize u i -
      ∑ j, (classSize v j : ℝ) ^ 2) /
    ((Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize v j : ℝ) ^ 2)

end Matrices

/-- `y = a + b x` is a least-squares line for the observations `(x k, y k)`, `k ∈ s`: no line has a
smaller sum of squared errors. The regression coefficient is the slope `b`. -/
def IsLeastSquaresLine {α : Type*} (s : Finset α) (x y : α → ℝ) (a b : ℝ) : Prop :=
  ∀ a' b', ∑ k ∈ s, (y k - (a + b * x k)) ^ 2 ≤ ∑ k ∈ s, (y k - (a' + b' * x k)) ^ 2

/-! ### Object triples (Section 4) -/

section Triples

variable {S : Type*} [Fintype S] [DecidableEq S]

variable (S) in
/-- The ordered triples `(r, s, t)` of distinct objects. -/
def triples : Finset (S × S × S) := {t | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

/-- `sign(p_{rs} - p_{rt})`, the order information of the matrix `P` on the triple `(r, s, t)`. -/
noncomputable def order (P : S → S → ℝ) (t : S × S × S) : ℝ :=
  Real.sign (P t.1 t.2.1 - P t.1 t.2.2)

/-- The triple of the rows of `Q` that `ψ` matches to the triple `t` of rows of `P`. -/
def mapTriple (ψ : Equiv.Perm S) (t : S × S × S) : S × S × S := (ψ t.1, ψ t.2.1, ψ t.2.2)

/-- The number `Con` of concordant triples: those with
`sign(p_{rs} - p_{rt}) sign(q_{ψ(r)ψ(s)} - q_{ψ(r)ψ(t)}) = 1`. -/
noncomputable def con (P Q : S → S → ℝ) (ψ : Equiv.Perm S) : ℕ :=
  #{t ∈ triples S | order P t * order Q (mapTriple ψ t) = 1}

/-- The number `Dis` of discordant triples: those with
`sign(p_{rs} - p_{rt}) sign(q_{ψ(r)ψ(s)} - q_{ψ(r)ψ(t)}) = -1`. -/
noncomputable def dis (P Q : S → S → ℝ) (ψ : Equiv.Perm S) : ℕ :=
  #{t ∈ triples S | order P t * order Q (mapTriple ψ t) = -1}

/-- `Λ(ψ) = ∑ p̃_{rst} q̃_{ψ(r)ψ(s)ψ(t)}`, for the three-argument functions
`p̃_{rst} = sign(p_{rs} - p_{rt})` and `q̃`. The sum is over the triples of distinct objects, like
Eq. (18). The paper prints it over `r, s, t` without the word "distinct"; the triples with `r = s`
or `r = t` would add terms that are not 0. -/
noncomputable def tripleProduct (P Q : S → S → ℝ) (ψ : Equiv.Perm S) : ℝ :=
  ∑ t ∈ triples S, order P t * order Q (mapTriple ψ t)

end Triples

end Hubert1985

-- END SHARED DEFINITIONS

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
      ∑ j, (classSize v j : ℝ) ^ 2) - ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 := by
  sorry

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
/-- Section 2: Rand's index `A / C(n, 2)` is the probability that the two partitions agree on a pair
of objects picked at random. -/
theorem rand_eq_probability (u : S → ι) (v : S → κ) :
    (uniformOn (pairs S : Set (Finset S))).real {p | Together u p ↔ Together v p} =
      agreements u v / numPairs S := by
  sorry

/-! ### Section 2.1: corrections for chance -/

/-- **Eq. (2)**: the expected number of object pairs of type (i). -/
theorem equation2 (u : S → ι) (v : S → κ) :
    nullMean u v withinBoth = within u * within v / numPairs S := by
  sorry

/-- Section 2.1: the expected number of objects in a cell, and the expected number of object pairs
of type (i) in a cell. -/
theorem cell_means (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    nullMean u v (fun u' v' => (cell u' v' i j : ℝ)) =
        classSize u i * classSize v j / Fintype.card S ∧
      nullMean u v (fun u' v' => ((cell u' v' i j).choose 2 : ℝ)) =
        ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2 := by
  sorry

/-- **Eq. (3)**: the expectation of Rand's index. -/
theorem equation3 (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => agreements u' v' / numPairs S) =
      1 + 2 * (within u * within v) / numPairs S ^ 2 - (within u + within v) / numPairs S := by
  sorry

/-- **Eq. (5)**: the adjusted Rand index is Rand's index in the form (4), with the maximum index 1.
It is bounded above by 1, and its expectation is 0. When both partitions have one class only, or
both have classes of one object only, (5) is `0 / 0`, which is 0 in Lean. -/
theorem equation5 (u : S → ι) (v : S → κ) :
    corrected (agreements u v / numPairs S) 1
        (nullMean u v fun u' v' => agreements u' v' / numPairs S) = adjustedRand u v ∧
      adjustedRand u v ≤ 1 ∧ nullMean u v adjustedRand = 0 := by
  sorry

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
        corrected (withinBoth u v) (within u) (nullMean u v withinBoth) := by
  sorry

/-! ### Section 2.2: the correction of Morey and Agresti -/

/-- **Eq. (7)**: the expectation of `∑ n_{ij}²`. -/
theorem equation7 (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ∑ i, ∑ j, (cell u' v' i j : ℝ) ^ 2) =
      ∑ i, ∑ j, (classSize u i : ℝ) ^ 2 * (classSize v j : ℝ) ^ 2 /
          ((Fintype.card S : ℝ) * (Fintype.card S - 1)) +
        (Fintype.card S : ℝ) ^ 2 / (Fintype.card S - 1) -
        (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2) / (Fintype.card S - 1) := by
  sorry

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
      (∃ x y, u x ≠ u y) ∧ ∃ x y, v x ≠ v y) := by
  sorry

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
          fun u' v' => (typeIV u' v' : ℝ)) = 1 / 11 := by
  sorry

/-! ### Section 3: comparing two proximity matrices -/

/-- **Eqs. (8) and (9)**: for the 0-1 matrices of Table 4, the cross product counts the ordered
object pairs of type (i). -/
theorem equation9 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u same) (proximity w same) ψ =
        #{x ∈ (univ : Finset S).offDiag | u x.1 = u x.2 ∧ (w ∘ ψ) x.1 = (w ∘ ψ) x.2} ∧
      crossProduct (proximity u same) (proximity w same) ψ =
        ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) := by
  sorry

/-- Section 3.0.2: the regression coefficient `b_QP`, in the prediction of the off-diagonal entries
of `Q` from those of `P` by least squares. The entries of `P` are not all equal. -/
theorem regression_bQP (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S) (h0 : within u ≠ 0)
    (h1 : within u ≠ numPairs S) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (univ : Finset S).offDiag (fun x => proximity u same x.1 x.2)
      (fun x => proximity w same (ψ₀ x.1) (ψ₀ x.2)) a b) ↔
        b = (withinBoth u (w ∘ ψ₀) - within u * within (w ∘ ψ₀) / numPairs S) /
          (within u * (1 - within u / numPairs S)) := by
  sorry

/-- **Eq. (10)**: the cross product of the weighted matrices of Table 5. -/
theorem equation10 (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ i, ∑ i', ∑ j, ∑ j', (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i' j' * p i i' * q j j' -
        ∑ i, ∑ j, cell u (w ∘ ψ) i j * p i i * q j j := by
  sorry

/-- **Eqs. (14) and (15)**: with the weights `p̄_{ii} = 1 / n_{i.}` and `q̄_{jj'} = 1 / n_{.j}` for
`j ≠ j'`, the index is a linear transformation of the chi-square statistic. -/
theorem equation15 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hw : Function.Surjective w) :
    chiSquare u (w ∘ ψ) = -(Fintype.card S : ℝ) *
        crossProduct (proximity u fun i i' => if i = i' then 1 / (classSize u i : ℝ) else 0)
          (proximity w fun j j' => if j = j' then 0 else 1 / (classSize w j : ℝ)) ψ +
      Fintype.card S * (Fintype.card κ - 1) := by
  sorry

/-- **Eqs. (16) and (17)**: with the weights `p̄_{ii} = 1 / n_{i.}` and `q̄_{jj'} = 1` for `j ≠ j'`,
the index is a linear transformation of the Goodman-Kruskal statistic `τ_b`. -/
theorem equation17 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hw : ∃ x y, w x ≠ w y) :
    tauB u (w ∘ ψ) = -(Fintype.card S : ℝ) /
        ((Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize w j : ℝ) ^ 2) *
          crossProduct (proximity u fun i i' => if i = i' then 1 / (classSize u i : ℝ) else 0)
            (proximity w fun j j' => if j = j' then 0 else 1) ψ + 1 := by
  sorry

/-- Section 3.2: the table that a random permutation induces has the generalized hypergeometric
distribution. -/
theorem table_law (u : S → ι) (w : S → κ) (t : ι → κ → ℕ)
    (hrow : ∀ i, ∑ j, t i j = classSize u i) (hcol : ∀ j, ∑ i, t i j = classSize w j) :
    (𝔼 ψ : Equiv.Perm S, if cell u (w ∘ ψ) = t then (1 : ℝ) else 0) =
      (∏ i, ((classSize u i)! : ℝ)) * (∏ j, ((classSize w j)! : ℝ)) /
        ((Fintype.card S)! * ∏ i, ∏ j, ((t i j)! : ℝ)) := by
  sorry

/-- Section 3.2: the null model of Section 2 and the random permutations give each function of the
table the same mean. -/
theorem nullMean_eq_expect_perm (u : S → ι) (w : S → κ) (F : (ι → κ → ℕ) → ℝ) :
    nullMean u w (fun u' v' => F (cell u' v')) = 𝔼 ψ : Equiv.Perm S, F (cell u (w ∘ ψ)) := by
  sorry

/-- Section 3.3: the expectation of the cross product of the weighted matrices. -/
theorem expect_crossProduct (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) :
    𝔼 ψ : Equiv.Perm S, crossProduct (proximity u p) (proximity w q) ψ =
      1 / ((Fintype.card S : ℝ) * (Fintype.card S - 1)) *
        (∑ i, ∑ i', (classSize u i : ℝ) * classSize u i' * p i i' - ∑ i, classSize u i * p i i) *
        (∑ j, ∑ j', (classSize w j : ℝ) * classSize w j' * q j j' -
          ∑ j, classSize w j * q j j) := by
  sorry

/-- Section 3.1: the expectation of the index (12) is `R C`, for the `R` classes of `U` and the `C`
classes of `V`. Every class has at least two objects: otherwise a term of (12) is a quotient by 0.
-/
theorem expect_equation12 (u : S → ι) (w : S → κ) (hu : ∀ i, 2 ≤ classSize u i)
    (hw : ∀ j, 2 ≤ classSize w j) :
    𝔼 ψ : Equiv.Perm S, ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) /
        ((classSize u i : ℝ) * (classSize u i - 1) * (classSize w j * (classSize w j - 1)) /
          ((Fintype.card S : ℝ) * (Fintype.card S - 1))) = Fintype.card ι * Fintype.card κ := by
  sorry

/-- Section 3.3: the expectation of the chi-square statistic. -/
theorem expect_chiSquare (u : S → ι) (w : S → κ)
    (hu : Function.Surjective u) (hw : Function.Surjective w) :
    𝔼 ψ : Equiv.Perm S, chiSquare u (w ∘ ψ) =
      Fintype.card S * ((Fintype.card ι : ℝ) - 1) * (Fintype.card κ - 1) /
        (Fintype.card S - 1) := by
  sorry

/-- Section 3.3: the expectation of the Goodman-Kruskal statistic `τ_b`. -/
theorem expect_tauB (u : S → ι) (w : S → κ) (hu : Function.Surjective u) (hw : ∃ x y, w x ≠ w y) :
    𝔼 ψ : Equiv.Perm S, tauB u (w ∘ ψ) = ((Fintype.card ι : ℝ) - 1) / (Fintype.card S - 1) := by
  sorry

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
          ∑ i, ∑ j, ((classSize u i : ℝ) - 1) * (classSize w j - 1) * cell u (w ∘ ψ) i j) := by
  sorry

/-- **Eq. (20)**: the form of (19) that compares with the numerator of the adjusted Rand index, Eq.
(21). -/
theorem equation20 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ =
      4 * ((Fintype.card S : ℝ) - 1) * ∑ i, ∑ j, (((cell u (w ∘ ψ) i j).choose 2 : ℝ) -
        ((classSize u i).choose 2 : ℝ) * (classSize w j).choose 2 / (Fintype.card S).choose 2 *
          (cell u (w ∘ ψ) i j / ((classSize u i : ℝ) * classSize w j / Fintype.card S))) := by
  sorry

/-- Section 4.1: `Con - Dis` has the expectation 0, for all proximity matrices `P` and `Q`. -/
theorem expect_con_sub_dis (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) = 0 := by
  sorry

/-- Section 4.2: the bounds (i) to (iv) on `Con - Dis`. Each of (i), (iii) and (iv) is at least
(ii), which is at least `|Con - Dis|`. -/
theorem bounds (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    |(con P Q ψ : ℝ) - dis P Q ψ| ≤ (con P Q ψ : ℝ) + dis P Q ψ ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤
        (Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2) ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤ ∑ t ∈ triples S, |order P t| ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤ ∑ t ∈ triples S, |order Q t| := by
  sorry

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
        2 * ∑ i, (classSize u i : ℝ) * (classSize u i - 1) * (Fintype.card S - classSize u i) := by
  sorry

/-- Section 4.2: the indices with the bounds (i) to (iv) are between -1 and 1. -/
theorem abs_index_le_one (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    |((con P Q ψ : ℝ) - dis P Q ψ) /
        ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2))| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / ((con P Q ψ : ℝ) + dis P Q ψ)| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / (∑ t ∈ triples S, |order P t|)| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / (∑ t ∈ triples S, |order Q t|)| ≤ 1 := by
  sorry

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
  sorry

/-- Section 4.2: the index based on (iii) is the regression coefficient in predicting the order
information of `Q` from that of `P`. Some triple is untied in `P`. -/
theorem regression_iii (P Q : S → S → ℝ) (ψ : Equiv.Perm S)
    (hP : ∑ t ∈ triples S, |order P t| ≠ 0) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (triples S) (order P) (fun t => order Q (mapTriple ψ t)) a b) ↔
      b = ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| := by
  sorry

omit [Fintype ι] [Fintype κ] in
/-- Section 4.2: with the bound (i), the index is less than 1 for all pairs of partitions. -/
theorem index_i_lt_one (hn : 3 ≤ Fintype.card S) (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    ((con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ) /
      ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) < 1 := by
  sorry

/-- Section 4.2: the indices with the bounds (i), (iii) and (iv) have the expectation 0. -/
theorem expect_index (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) /
        ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) = 0 ∧
      𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| = 0 ∧
      𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order Q t| = 0 := by
  sorry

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
            dis (proximity u same) (proximity w same) ψ) = c := by
  sorry

end Hubert1985Challenge
