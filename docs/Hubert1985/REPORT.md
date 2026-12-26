# Audit of the paper and the formalization

Paper: L. Hubert, P. Arabie, *Comparing partitions*, Journal of Classification 2 (1985), 193-218,
<https://doi.org/10.1007/BF01908075>. The audit was made against the printed pages, since the paper
exists only as a scan. The paper numbers its equations and tables, and states its other claims in
running text. Those have labels of their own, listed in [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- The mathematical claims of the paper are stated and proved, those in running text included. A claim that
  is false as printed is proved in a corrected form, with a counterexample to the printed one (Section 3).
- The results that the paper cites are proved in
  [`Hubert1985/External/`](../../Hubert1985/External): the law and the moments of the contingency table of
  two random partitions, and the expectation of the triple cross product (Section 2).
- `lake build` succeeds, with `sorry` only in the Challenge, whose theorems the Solution proves. No
  declaration uses an axiom beyond [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks this for every declaration of the library.
- Comparator accepts the Solution of [`palomar/Hubert1985/`](../../palomar/Hubert1985).
- The proofs follow the arguments that the paper gives, with differences in detail (Section 7).

Notation, as in the paper: `n` objects; two partitions `U` and `V` with `R` and `C` classes; `n_{ij}` for
the cells of their contingency table, `n_{i.}` and `n_{.j}` for the class sizes. The report also writes
`N = C(n, 2)`, `T = ∑ C(n_{ij}, 2)`, `T_U = ∑ C(n_{i.}, 2)`, `T_V = ∑ C(n_{.j}, 2)`, and `E` for the
expectation when the partitions are random with the given class sizes.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed | E5: the index with the bound (ii), `(Con - Dis) / (Con + Dis)`, is not corrected for chance |
| Errors that a condition or a reading repairs | E1: the raw indices do lie within fixed bounds. E2: the object pairs of types (iii) and (iv) lead to the adjusted Rand index when they are taken together, and not when one of the types is taken alone. E3: the geometric mean of two corrected indices loses their sign. E4: the sum that defines `Λ` has to be over distinct objects |
| Typos | E6 |
| Missing hypotheses | for (5), that the partitions are not both a single class, nor both only singletons; classes of at least two objects for (12), nonempty classes for (14) and (15), at least two classes for (17), and for (7) to exceed (6); entries that are not all equal for the regression coefficients (Section 4) |
| Redundant hypotheses | the index with the bound (i) is less than 1 for all partitions of at least three objects; Section 4.1 holds for all proximity matrices (Section 5) |
| Use of cited results | correct, as far as the sources were read (Section 2) |

Apart from the case `0/0` of (5), none of these touches the adjusted Rand index, its expectation, or the criticism of the correction of
Morey and Agresti.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| The mean of `T` | Eq. (2), p. 197 | Hubert 1977, Klastorin 1985, Fowlkes and Mallows 1983 | [`External.FowlkesMallows1983.mean_T`](../../Hubert1985/External/FowlkesMallows1983/Moments.lean#L219) | from the factorial moments, as Fowlkes and Mallows derive it (p. 568) |
| The factorial moments of a cell | p. 198: the expected number of objects, and of object pairs, in a cell, which the paper states without a source | Fowlkes and Mallows 1983 | [`External.FowlkesMallows1983.factorial_moment`](../../Hubert1985/External/FowlkesMallows1983/Moments.lean#L187) | the formalization's own: the source gives no proof. A random permutation takes a tuple of distinct objects to each such tuple with the same probability |
| The generalized hypergeometric law of the table | Sections 2.1 and 3.2 | Fowlkes and Mallows 1983, who cite Lancaster 1969 | [`External.FowlkesMallows1983.hypergeometric_law`](../../Hubert1985/External/FowlkesMallows1983/Moments.lean#L131) | the formalization's own: the partitions with a given table are counted class by class |
| The expectation of `Λ(ψ)` is 0 | Section 4.1, p. 215 | Hubert, Golledge, Costanzo, Gale 1985 | [`External.HubertGolledgeCostanzoGale1985.expect_tripleProduct`](../../Hubert1985/External/HubertGolledgeCostanzoGale1985/Expectation.lean#L31) | the formalization's own: exchanging the last two objects of a triple changes the sign of its order information |

The chapter of Hubert, Golledge, Costanzo and Gale was not read. Its result is stated as the paper uses it.
Hubert (1977) and Klastorin (1985) were not read either: the paper names them beside Fowlkes and Mallows
for the same equation.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The slope of a least-squares line; the correlation is the geometric mean of the two slopes, up to the sign | Sections 3.0.2 and 4.2 | [`LeastSquares.isLeast_iff`](../../Hubert1985/Basic/Statistics/LeastSquares.lean#L68) and [`LeastSquares.abs_correlation`](../../Hubert1985/Basic/Statistics/LeastSquares.lean#L129), in [`Hubert1985/Basic/Statistics/LeastSquares.lean`](../../Hubert1985/Basic/Statistics/LeastSquares.lean) |
| Random partitions with given class sizes are a fixed pair, one of them composed with a random permutation | Section 3.2 | [`nullMean_eq_expect_perm`](../../Hubert1985/RandIndex/NullModel.lean#L36) |
| Averages of a function of the images of distinct points under a random permutation | Section 3.3, for `E(Γ(ψ))` | [`Hubert1985/Basic/GroupTheory/PermExpect.lean`](../../Hubert1985/Basic/GroupTheory/PermExpect.lean) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Fowlkes and Mallows, the mean of `T` | Eq. (2) | correct |
| Fowlkes and Mallows, the law of the table | Section 3.2 | correct |
| Hubert, Golledge, Costanzo, Gale, `E(Λ) = 0` | Section 4.1 | correct for the sum over distinct objects (E4) |
| Morey and Agresti, Eq. (6) | Section 2.2 | the paper's criticism is right: (6) takes the square of the expectation for the expectation of the square ([`equation6`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L32), [`equation7_sub_equation6`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L57)). The article was read only as an abstract. Sundqvist, Chiquet and Rigaill (Section 10) confirm the error, and note that Morey and Agresti use a multinomial model, in which the class sizes are not fixed |
| Wallace; Fowlkes and Mallows, their indices | Section 2 | correct |

The other citations give context: the history of the Rand index, tests of significance, the analogous
measures of rank correlation (Kendall, Goodman and Kruskal, Somers), and complexity.

## 3. Errors and gaps in the paper

### E1. Section 2, p. 197: the raw indices lie within fixed bounds

> the relative sizes for each of these raw indices are difficult to evaluate and compare since they are
> neither measures of departure from a common baseline nor are they normalized to lie within certain fixed
> bounds (e.g., 0 and 1 or ±1)

The first half is right: no index of Section 2 has a constant expectation ([`rawIndex_not_corrected`](../../Hubert1985/RandIndex/RawIndices.lean#L83)). The
second is not. `A / N`, `D / N`, both indices of Wallace and that of Fowlkes and Mallows are between 0 and
1, and `(A - D) / N` is between -1 and 1. The paper itself reads the first ones as probabilities. What
depends on the class sizes is whether a bound can be reached: when `T_U ≠ T_V`, for instance, the Rand index is
less than 1 for all partitions with these class sizes.
Lean: [`rand_mem_Icc`](../../Hubert1985/RandIndex/RawIndices.lean#L138), [`disagreement_mem_Icc`](../../Hubert1985/RandIndex/RawIndices.lean#L147), [`difference_mem_Icc`](../../Hubert1985/RandIndex/RawIndices.lean#L156), [`wallace_mem_Icc`](../../Hubert1985/RandIndex/RawIndices.lean#L164),
[`fowlkesMallows_mem_Icc`](../../Hubert1985/RandIndex/RawIndices.lean#L174), [`rand_lt_one`](../../Hubert1985/RandIndex/RawIndices.lean#L182).

### E2. Section 2.1, p. 199: the pairs of types (iii) and (iv) lead to (5) together, not each alone

> the use of type (iii) or (iv) object pairs and a minimum index of 0 would still lead directly to (5)

This holds for the disagreements `D`, the pairs of both types together ([`corrected_disagreements`](../../Hubert1985/RandIndex/Chance.lean#L291)). The sentence before it speaks of "raw indices based on types (iii) and (iv) object pairs", which
makes this the likelier meaning. It is false for one of the types alone. The number of pairs of type (iii) is `T_V - T`, and with the minimum 0 its
corrected index is `(T - E(T)) / (T_V - E(T))`. For type (iv) it is `(T - E(T)) / (T_U - E(T))`. These are
the corrected indices of Wallace, with `T_V` or `T_U` in the place of `(T_U + T_V) / 2`. For the partitions of Table 3 they are `1/6` and
`1/11`, and the adjusted Rand index is `2/17`.
Lean: [`corrected_typeIII`](../../Hubert1985/RandIndex/Chance.lean#L304), [`corrected_typeIV`](../../Hubert1985/RandIndex/Chance.lean#L316), [`table3_typeIII_typeIV`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L301).

The sentence before it, that the choice among the types is "more or less irrelevant", has the same limit.
The counts of Table 2 are linear functions of each other for fixed class sizes, and the form (4) is
invariant when the maximum index is transformed with the index ([`corrected_table2`](../../Hubert1985/RandIndex/Chance.lean#L277)). A bound chosen for one
type, such as 0 for the pairs of type (iii), is a different bound for another.

### E3. Pp. 199 and 205: a geometric mean loses the sign of the index

The paper combines two nonsymmetric indices by their geometric mean:

- the two corrected indices of Wallace (p. 199);
- the regression coefficients `b_QP` and `b_PQ`, "thus yielding the conventional correlation between the
  off-diagonal entries of P and Q" (p. 205).

The two indices have the same sign, so their product is not negative, and its square root is the absolute
value of the correlation. When two partitions agree less than expected by chance, the correlation is
negative and the geometric mean is positive. In particular, the geometric mean is not corrected for chance:
its expectation is positive unless both indices are 0 almost surely. The formulas are right with the sign of
`T - E(T)` put back. The geometric mean of p. 216, of the indices with the bounds (iii) and (iv), serves only to find
"another possible bound", and `Con - Dis` divided by that bound keeps its sign.
Lean: [`geometric_mean_corrected_wallace`](../../Hubert1985/RandIndex/Chance.lean#L367) and [`geometric_mean_eq_abs_correlation`](../../Hubert1985/MatrixComparison/Regression.lean#L251) with absolute values,
[`correlation_nonneg_iff`](../../Hubert1985/MatrixComparison/Regression.lean#L261) for the sign, [`geometric_mean_eq_corrected`](../../Hubert1985/RandIndex/Chance.lean#L399) for the form (4) when `T ≥ E(T)`, and
[`geometric_mean_iii_iv`](../../Hubert1985/ObjectTriples/Normalization.lean#L279), [`correlation_eq`](../../Hubert1985/ObjectTriples/Normalization.lean#L291) for the triples.

### E4. Section 4.1, p. 215: `Λ` is a sum over distinct objects

The index `Λ(ψ₀)` is printed as a sum over all `r`, `s`, `t`, while Eq. (18), which it restates, is over
distinct ones. The terms with `r = s` or `r = t` are not 0, because the diagonal of the matrices is 0: they
add `2 ∑ n_{ij} (n_{ij} - 1)`. With them, `Λ` is not `Con - Dis` and its expectation is not 0: it is `4/3`
for three objects and the class sizes `(2, 1)` in both partitions. Lean defines
[`tripleProduct`](../../palomar/Hubert1985/Challenge.lean#L255) over the distinct triples ([`con_sub_dis`](../../Hubert1985/ObjectTriples/Counts.lean#L109), [`expect_con_sub_dis`](../../Hubert1985/ObjectTriples/Normalization.lean#L26)).

### E5. Section 4.2, p. 217: the bound (ii) does not give an index corrected for chance

> In short, each of the bounds in (i) through (iv) leads to an index that is corrected for chance

The bounds (i), (iii) and (iv) depend only on the class sizes, so the expectation 0 of `Con - Dis` gives
expectation 0 to the index ([`expect_index`](../../Hubert1985/ObjectTriples/Normalization.lean#L370)). The bound (ii), `Con + Dis`, depends on the table. The
expectation of the quotient is then not the quotient of the expectations: for three objects and the class
sizes `(2, 1)` in both partitions, the index is `1` with the probability `1/3` and `-1` with the
probability `2/3`, and its expectation is `-1/3` ([`expect_index_ii`](../../Hubert1985/ObjectTriples/Normalization.lean#L382)). It is not another constant either: for
four objects the sizes `(2, 2)` in both partitions give `-1/3`, and the sizes `(3, 1)` give `-1/2`
([`index_ii_not_corrected`](../../Hubert1985/ObjectTriples/Normalization.lean#L413)). The index is still between -1 and 1
([`abs_index_le_one`](../../Hubert1985/ObjectTriples/Normalization.lean#L351)), and the difference of two conditional probabilities ([`probability_ii`](../../Hubert1985/ObjectTriples/Normalization.lean#L121)).

### E6. Typos

| Where | Printed | Correct |
| --- | --- | --- |
| p. 198, before "invariant under positive linear transformations" | (3) | (4) |
| p. 215, "an index corrected for chance in (3)" | (3) | (4) |
| p. 202, the objects of the classes `A_2` to `A_R` | the last index of a class is its size, as in `O_{n_{1.}+1}, …, O_{n_2}` | the sums of the sizes, `O_{n_{1.}+1}, …, O_{n_{1.}+n_{2.}}` |
| p. 213, discordant triples, second alternative | `q_{ψ₀(r)ψ₀(t)}` twice | `p_{rs} = q_{ψ₀(r)ψ₀(t)} = 0` and `p_{rt} = q_{ψ₀(r)ψ₀(s)} = 1` |
| p. 213, Eq. (18) | `q_{ψ₀(r)} q_{ψ₀(t)}` | `q_{ψ₀(r)ψ₀(t)}` |
| p. 214, the sign of the contribution of a cell | "greater than or equal to its expectation" | "greater or less than its expectation"; at equality the contribution is at most 0 ([`tripleContribution_of_expectation`](../../Hubert1985/ObjectTriples/Counts.lean#L559)) |
| p. 216, the bound (i) in the text | `n(n - 1)(n - 2))` | `n(n - 1)(n - 2)` |
| The references | Wallace (1983), pp. 569-579; "Mirkin 1970" in the text; Morey and Agresti, "An Adjustment of the Rand Statistic" | pp. 569-576 (a comment by another author follows); Mirkin and Chernyi 1970, as in the list; "An Adjustment to the Rand Statistic" |

## 4. Missing hypotheses

| Where | Missing hypothesis | Without it | In the formalization |
| --- | --- | --- | --- |
| Section 2.1, Eq. (5) | not both partitions have a single class, and not both only singletons | the index is `0/0` | [`expected_lt_mean_iff`](../../Hubert1985/RandIndex/Chance.lean#L221); [`equation5`](../../Hubert1985/RandIndex/Chance.lean#L140) holds for all partitions, with Lean's value 0 for `0/0` |
| Section 2.2: "In general, (7) is larger than (6)" | each partition has at least two classes | the difference is 0 when one partition has a single class | [`equation6_lt_equation7_iff`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L139), an equivalence |
| Section 3.1, Eq. (12) and its expectation `RC` | every class of `U` and of `V` has at least two objects | the weight of a class with one object is a quotient by 0 | [`expect_relativeIndex`](../../Hubert1985/MatrixComparison/Normalization.lean#L135), [`relativeIndex_le`](../../Hubert1985/MatrixComparison/ChiSquare.lean#L94) (the bound holds for all classes, with Lean's value 0 for a quotient by 0) |
| Section 3.1, Eqs. (14) and (15) | the classes of `V` are not empty | `C` counts an empty class, which adds nothing to the sum | [`equation14`](../../Hubert1985/MatrixComparison/ChiSquare.lean#L209), [`equation15`](../../Hubert1985/MatrixComparison/ChiSquare.lean#L264) |
| Section 3.1, Eq. (17) | `V` has at least two classes | `n² - ∑ n_{.j}² = 0`, the denominator of `τ_b` | [`equation17`](../../Hubert1985/MatrixComparison/ChiSquare.lean#L310) |
| Section 3.3, the expectations of `χ²` and `τ_b` | the classes are not empty; two classes in `V` for `τ_b` | as above | [`expect_chiSquare`](../../Hubert1985/MatrixComparison/Normalization.lean#L241), [`expect_tauB`](../../Hubert1985/MatrixComparison/Normalization.lean#L265) |
| Sections 3.0.2 and 4.2, the regression coefficients | the entries used for the prediction are not all equal | every line through the mean fits as well | [`regression_bQP`](../../Hubert1985/MatrixComparison/Regression.lean#L133), [`regression_iii`](../../Hubert1985/ObjectTriples/Normalization.lean#L247) |

The paper speaks of the classes of a partition, which are not empty by the usual convention. The conditions that
exclude empty classes come from the representation (Section 6), and the others are conditions that a reader has to
add.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Section 4.2, p. 216: with the bound (i) the index "could never attain the value of 1.00 if U and V has more than two classes and/or if any class in U or V had more than two objects" | both alternatives: the index is less than 1 for all partitions of at least three objects, since the triples on three given objects cannot all be concordant | [`index_i_lt_one`](../../Hubert1985/ObjectTriples/Normalization.lean#L184) |
| Section 4.1: `E(Con - Dis) = 0` | that `P` and `Q` are the 0-1 matrices of partitions | [`expect_con_sub_dis`](../../Hubert1985/ObjectTriples/Normalization.lean#L26), for all square matrices |
| Section 4.2, the regression coefficients, the bounds and their expectations | the same | [`regression_iii`](../../Hubert1985/ObjectTriples/Normalization.lean#L247), [`abs_index_le_one`](../../Hubert1985/ObjectTriples/Normalization.lean#L351), [`expect_index`](../../Hubert1985/ObjectTriples/Normalization.lean#L370) |

## 6. How the formalization reads the paper

- A partition is the map that gives each object its class, `u : S → ι`, with `R = |ι|`. A class may be
  empty; a statement that needs nonempty classes says so. [`existsUnique_classes`](../../Hubert1985/RandIndex/PairTypes.lean#L79) connects the map with a
  family of disjoint sets with the union `S`.
- In Section 2, `E` is the average over all pairs of partitions with the class sizes of `U` and `V`
  ([`nullMean`](../../palomar/Hubert1985/Challenge.lean#L171)). From Section 3.2 on, it is the average over the permutations of the objects, as in the
  paper. [`nullMean_eq_expect_perm`](../../Hubert1985/RandIndex/NullModel.lean#L36) proves that both give each function of the table the same mean, and
  [`table_law`](../../Hubert1985/MatrixComparison/Normalization.lean#L34) that the table has the generalized hypergeometric distribution.
- The rows of the matrix `Q` have their own class labels `w`, and the permutation `ψ₀` of Section 3.0.1
  matches them to the rows of `P`, so that `V` is `w ∘ ψ₀`. [`exists_matching`](../../Hubert1985/MatrixComparison/CrossProduct.lean#L29) gives such a permutation for
  each `V` with the class sizes of `w`.
- A raw index "corrected for chance" has a constant expectation over the partitions with given class sizes,
  whatever the sizes. That Section 2's indices are not is proved with an example of two pairs of sizes.
- Division by 0 is 0, Lean's convention. When both partitions have one class only, or both have singletons
  only, (5) is `0/0`, and the Lean value is 0. [`expected_lt_mean_iff`](../../Hubert1985/RandIndex/Chance.lean#L221) says that these are the only cases.
- "Regression coefficient" is the slope of a least-squares line, over the pairs of distinct objects in
  Section 3.0.2, and over the triples of distinct objects in Section 4.2.
- "For reasonable cell sizes that allow us to ignore the -1s" (p. 214) is replaced by an exact threshold: a cell
  adds to `Con - Dis` when its size exceeds the expected size by more than a number between 0 and 1.
- "Slightly different", for the components of the two geometric means of p. 205, is read as different, by
  the example of Table 3 ([`table3_regression`](../../Hubert1985/MatrixComparison/Regression.lean#L299)). "Not necessarily small", for the difference of (7) and (6),
  is read as unbounded: for two partitions into singletons it is `n - 1` ([`equation7_sub_equation6_singletons`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L165)).

## 7. Departures from the paper's proofs

No proof replaces an argument that the paper spells out. Three proofs differ from its remarks in detail:

| Claim | The paper | The formalization | Reason |
| --- | --- | --- | --- |
| Section 4, p. 214: the sign of the contribution of a cell to `Con - Dis` | ignores the `-1`s "for reasonable cell sizes" | the exact threshold: the expected size of the cell plus a number between 0 and 1 ([`threshold_eq`](../../Hubert1985/ObjectTriples/Counts.lean#L544), [`tripleContribution_of_expectation`](../../Hubert1985/ObjectTriples/Counts.lean#L559)) | the remark is an approximation, without a precise statement |
| Section 4.2, p. 216: the index with the bound (i) is less than 1 | the triples that are tied when there are more than two classes, or a class of more than two objects | any three objects have a triple that is not concordant ([`index_i_lt_one`](../../Hubert1985/ObjectTriples/Normalization.lean#L184)) | the paper's conditions are not needed (Section 5) |
| Section 2.2, p. 200: the difference of (7) and (6) is "not necessarily small" | the example of Table 3, where it is 2.2 | partitions into singletons, where it is `n - 1` ([`equation7_sub_equation6_singletons`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L165)) | one example does not show that the difference is unbounded (Section 6) |

The paper derives its formulas from each other in running text, and the proofs use the same earlier
formulas: (3) from (1) and (2), (5) from (3) and (4), (7) from (2), (9) from (10), (15) from (14), (17)
from (16), the expectations of Section 3.3 from the expectation of `Γ(ψ)`. Many claims are stated without
an argument; their proofs are the formalization's own, and [`paper_routes.tsv`](paper_routes.tsv) marks
them.

## 8. What each result depends on

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Table 2, Eq. (1) | [`table2_typeI`](../../Hubert1985/RandIndex/PairTypes.lean#L224), [`equation1`](../../Hubert1985/RandIndex/PairTypes.lean#L251) and the others of `PairTypes.lean` | none |
| Eq. (2), the mean of `T` | [`equation2`](../../Hubert1985/RandIndex/Chance.lean#L48) | Fowlkes and Mallows, `mean_T` |
| The expectations of a cell | [`cell_mean`](../../Hubert1985/RandIndex/Chance.lean#L63), [`equation2_cell`](../../Hubert1985/RandIndex/Chance.lean#L70) | Fowlkes and Mallows, `factorial_moment` |
| Eqs. (3) to (7), Table 3 | [`equation3`](../../Hubert1985/RandIndex/Chance.lean#L84), [`equation5`](../../Hubert1985/RandIndex/Chance.lean#L140), [`equation7`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L39) | Fowlkes and Mallows, `mean_T` |
| Eqs. (8) to (17) | [`equation9`](../../Hubert1985/MatrixComparison/CrossProduct.lean#L174) to [`equation17`](../../Hubert1985/MatrixComparison/ChiSquare.lean#L310) | none |
| Section 3.0.2, regression coefficients corrected for chance | [`bQP_eq_corrected`](../../Hubert1985/MatrixComparison/Regression.lean#L175), [`nullMean_bQP`](../../Hubert1985/MatrixComparison/Regression.lean#L234) | Fowlkes and Mallows, `mean_T` |
| Section 3.2, the law of the table | [`table_law`](../../Hubert1985/MatrixComparison/Normalization.lean#L34) | Fowlkes and Mallows, `hypergeometric_law` |
| Section 3.3, the expectations | [`expect_crossProduct`](../../Hubert1985/MatrixComparison/Normalization.lean#L64), [`expect_chiSquare`](../../Hubert1985/MatrixComparison/Normalization.lean#L241), [`expect_tauB`](../../Hubert1985/MatrixComparison/Normalization.lean#L265) | none |
| Eqs. (18) to (21) | [`equation18`](../../Hubert1985/ObjectTriples/Counts.lean#L98) to [`equation21`](../../Hubert1985/ObjectTriples/Counts.lean#L444) | none |
| Section 4.1, `E(Con - Dis) = 0`, and the indices corrected for chance | [`expect_con_sub_dis`](../../Hubert1985/ObjectTriples/Normalization.lean#L26), [`expect_index`](../../Hubert1985/ObjectTriples/Normalization.lean#L370) | Hubert, Golledge, Costanzo, Gale, `expect_tripleProduct` |

[`scripts/Audit.lean`](../../scripts/Audit.lean) prints the table for every result. [`scripts/route_check.py`](../../scripts/route_check.py) compares the results that
each proof uses with those that the paper's argument uses. The differences are recorded, each with its
reason, in [`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- The history of the Rand index and of its rediscoveries.
- The statements on computation: that the exact maximum of `T` for given class sizes, or of `Γ(ψ)`, is a
  "very difficult" problem (pp. 199, 212).
- The advice on tests of significance: approximations by moments, Monte Carlo samples of tables (pp. 200,
  210-211, 215). The formulas for higher moments are announced, not stated.
- The effect that Eq. (6) had on published comparisons of clustering methods, which the paper leaves open
  (p. 201).
- The analogies with measures of rank correlation (pp. 213, 216-217). The one with a mathematical content of
  its own is proved: the number of objects coded by a one in two 0-1 sequences is the statistic of Fisher's
  exact test ([`fisher_exact`](../../Hubert1985/ObjectTriples/Counts.lean#L201)).
- The extension from triples to `k`-tuples, which the paper does not pursue (p. 217).

## 10. The paper in the literature

Searched on 2026-12-26: Crossref, arXiv, publishers' pages and the web, for the works that the paper cites on
its formulas, the later work on the adjusted Rand index, its null model and its maximum, errata, and
formalizations. The works kept are those on the paper's own formulas and questions; applications are left out.
Those marked with an asterisk were read only as an abstract, or as a record of the journal, and are described from
that and from the later papers that cite them. In the others the relevant sections were read. No erratum was
found, and no work that notes E1 to E6.

### Before the paper

- W. M. Rand, *Objective criteria for the evaluation of clustering methods*, J. Amer. Statist. Assoc. 66 (1971),
  846-850, [doi:10.1080/01621459.1971.10482356](https://doi.org/10.1080/01621459.1971.10482356): the index
  `A / N`, computed from the contingency table.
- R. L. Brennan, R. J. Light\*, *Measuring agreement when two observers classify people into categories not defined
  in advance*, Brit. J. Math. Statist. Psych. 27 (1974), 154-163,
  [doi:10.1111/j.2044-8317.1974.tb00535.x](https://doi.org/10.1111/j.2044-8317.1974.tb00535.x): the mean and the
  variance of a count of agreeing pairs under random agreement.
- L. Hubert\*, *Nominal scale response agreement as a generalized correlation*, Brit. J. Math. Statist. Psych. 30
  (1977), 98-103, [doi:10.1111/j.2044-8317.1977.tb00728.x](https://doi.org/10.1111/j.2044-8317.1977.tb00728.x):
  simpler formulas for the same mean and variance, with fixed class sizes. The paper cites it for Eq. (2).
- E. B. Fowlkes, C. L. Mallows, *A method for comparing two hierarchical clusterings*, J. Amer. Statist. Assoc. 78
  (1983), 553-569, [doi:10.1080/01621459.1983.10478008](https://doi.org/10.1080/01621459.1983.10478008): the mean
  and the variance of `T` (p. 568) and also the mean of the Rand index (their Eq. (3.2)), which is Eq. (3) here. The
  paper cites them for Eq. (2) and not for Eq. (3).
- L. C. Morey, A. Agresti\*, *The measurement of classification agreement: an adjustment to the Rand statistic for
  chance agreement*, Educ. Psychol. Meas. 44 (1984), 33-37,
  [doi:10.1177/0013164484441003](https://doi.org/10.1177/0013164484441003): the correction for chance that
  Section 2.2 criticizes. The paper replaces its expectation by the exact one for fixed class sizes, Eq. (7).

No source before the paper was found for the adjusted Rand index (5), or for the formula (20) for the triples.

### Concurrent work

None was found.

### Since the paper

On the index and its null model:

- G. W. Milligan, M. C. Cooper\*, *A study of the comparability of external criteria for hierarchical cluster
  analysis*, Multivariate Behav. Res. 21 (1986), 441-458,
  [doi:10.1207/s15327906mbr2104_5](https://doi.org/10.1207/s15327906mbr2104_5), compare five criteria, the
  adjustments of Morey and Agresti and of Hubert and Arabie among them, and recommend the latter.
- D. Steinley\*, *Properties of the Hubert-Arabie adjusted Rand index*, Psychol. Methods 9 (2004), 386-396,
  [doi:10.1037/1082-989X.9.3.386](https://doi.org/10.1037/1082-989X.9.3.386), relates other indices to it,
  summarizes its properties across many conditions, and gives a test of significance.
- A. N. Albatineh, M. Niewiadomska-Bugaj, D. Mihalko\*, *On similarity indices and correction for chance agreement*,
  J. Classification 23 (2006), 301-313,
  [doi:10.1007/s00357-006-0017-z](https://doi.org/10.1007/s00357-006-0017-z), describe families of indices that
  coincide after the correction for chance.
- M. J. Warrens, *On the equivalence of Cohen's kappa and the Hubert-Arabie adjusted Rand index*, J. Classification
  25 (2008), 177-183, [doi:10.1007/s00357-008-9023-7](https://doi.org/10.1007/s00357-008-9023-7): the index is
  Cohen's kappa of the 2 × 2 table of the object pairs.
- N. X. Vinh, J. Epps, J. Bailey, *Information theoretic measures for clusterings comparison: variants, properties,
  normalization and correction for chance*, J. Mach. Learn. Res. 11 (2010), 2837-2854,
  [jmlr.org](https://www.jmlr.org/papers/volume11/vinh10a/vinh10a.pdf), apply the form (4), with the same null
  model, to the mutual information.
- D. Steinley, M. J. Brusco, L. Hubert\*, *The variance of the adjusted Rand index*, Psychol. Methods 21 (2016),
  261-272, [doi:10.1037/met0000049](https://doi.org/10.1037/met0000049), give the variance that the paper leaves to
  its references.
- A. J. Gates, Y.-Y. Ahn, *The impact of random models on clustering similarity*, J. Mach. Learn. Res. 18 (2017),
  no. 87, [arXiv:1701.06508](https://arxiv.org/abs/1701.06508): other null models than fixed class sizes change the
  expectation, and the conclusions of a comparison.
- D. Steinley, M. J. Brusco\*, *A note on the expected value of the Rand index*, Brit. J. Math. Statist. Psych. 71
  (2018), 287-299, [doi:10.1111/bmsp.12116](https://doi.org/10.1111/bmsp.12116), find the least and the greatest
  difference between the expectation of the paper and that of Morey and Agresti, which can grow with the number of
  objects, and call the latter a poor approximation.
- M. Gösgens, A. Tikhonov, L. Prokhorenkova, *Systematic analysis of cluster similarity indices: how to validate
  validation measures*, ICML 2021, PMLR 139, [arXiv:1911.04773](https://arxiv.org/abs/1911.04773), recommend a
  few indices, among them the correlation coefficient of the object pairs. It is the measure of p. 205, with the sign
  that the geometric mean loses (E3).
- M. J. Warrens, H. van der Hoef\*, *Understanding the adjusted Rand index and other partition comparison indices
  based on counting object pairs*, J. Classification 39 (2022), 487-509,
  [doi:10.1007/s00357-022-09413-z](https://doi.org/10.1007/s00357-022-09413-z), show that these indices reflect
  mostly the large classes when the class sizes are unbalanced.
- M. Sundqvist, J. Chiquet, G. Rigaill, *Adjusting the adjusted Rand index: a multinomial story*, Comput. Statist. 38
  (2023), 327-347, [arXiv:2011.08708](https://arxiv.org/abs/2011.08708), replace the fixed class sizes by a
  multinomial model, and confirm the error in the expectation of Morey and Agresti.
- J. E. Chacón, A. I. Rastrojo, *Minimum adjusted Rand index for two clusterings of a given size*, Adv. Data Anal.
  Classif. 17 (2023), 125-133, [arXiv:2002.03677](https://arxiv.org/abs/2002.03677): the least value of the index
  for given numbers of classes, and its least value overall, `-1/2`.
- W. L. Lippitt, E. J. Bedrick, N. E. Carlson, *Adjusted similarity measures and a violation of expectations*, a
  preprint of 2026, [arXiv:2601.10641](https://arxiv.org/abs/2601.10641), gives conditions under which an index of
  the form (4) has the expectation 0: a maximum and an expectation that are constant under the null model suffice. The
  bound (ii) of Section 4.2 does not meet them (E5); the preprint does not discuss it.

On the exact maximum of `T` for given class sizes, which the paper calls a very difficult problem (p. 199):

- I. C. Lerman, P. Peter, *Structure maximale pour la somme des carrés d'une contingence aux marges fixées ; une
  solution algorithmique programmée*, RAIRO
  Oper. Res. 22 (1988), 83-136, [doi:10.1051/ro/1988220200831](https://doi.org/10.1051/ro/1988220200831), and
  H. Messatfa, *Maximal association for the sum of squares of a contingency table*, RAIRO Oper. Res. 24 (1990),
  29-47, [doi:10.1051/ro/1990240100291](https://doi.org/10.1051/ro/1990240100291), and\* *An algorithm to maximize the
  agreement between partitions*, J. Classification 9 (1992), 5-15,
  [doi:10.1007/BF02618465](https://doi.org/10.1007/BF02618465). Lerman and Peter give an exact recursive algorithm
  of exponential time, and Messatfa bounds and a heuristic (1990), then an algorithm (1992).
- M. J. Brusco, D. Steinley\*, *A binary integer program to maximize the agreement between partitions*,
  J. Classification 25 (2008), 185-193,
  [doi:10.1007/s00357-008-9013-9](https://doi.org/10.1007/s00357-008-9013-9), and D. Steinley, G. Hendrickson,
  M. J. Brusco\*, *A note on maximizing the agreement between partitions: a stepwise optimal algorithm and some
  properties*, J. Classification 32 (2015), 114-126,
  [doi:10.1007/s00357-015-9169-z](https://doi.org/10.1007/s00357-015-9169-z): an integer program and a stepwise
  algorithm.
- M. Kovačević, I. Stanojević, V. Šenk, *On the entropy of couplings*, Inform. and Comput. 242 (2015), 369-382,
  [arXiv:1303.3235](https://arxiv.org/abs/1303.3235): finding the joint distribution with given marginals and the
  least entropy is strongly NP-hard, by reduction from 3-Partition, and by the same reduction so is the least Rényi
  entropy of every finite order `α ≥ 0` (their Section 3.3.2). The order 2 is the maximum of `∑ n_{ij}²`, so that the
  paper's "very difficult" has a proof.
- J. E. Chacón, *Explicit agreement extremes for a 2 × 2 table with given marginals*, J. Classification 38 (2021),
  257-263, [arXiv:2001.07415](https://arxiv.org/abs/2001.07415), gives the extreme values in closed form for two
  classes against two.
- H. Wang, *The approximation complexity of minimum-entropy and concave-cost couplings*, a preprint of December 2026,
  [arXiv:2612.12535](https://arxiv.org/abs/2612.12535), claims an additive approximation scheme for the least Rényi
  entropy of every positive rational order, which for the order 2 approximates the maximum of `∑ n_{ij}²` within a
  factor `1 - ε`.
- J. Liu, W. Wang, Q. Tian, W. Wang, *An EPTAS for comparing clusterings with prescribed cluster sizes*, a preprint of
  December 2026, [arXiv:2612.17939](https://arxiv.org/abs/2612.17939), quotes the paper's remark and claims an
  efficient approximation scheme for the least number of disagreements `D`, which is twice the excess of the bound
  `(T_U + T_V) / 2` over the maximum of `T`, and that no fully polynomial scheme exists unless P = NP.

On more than two objects at a time:

- J. E. Chacón, *A close-up comparison of the misclassification error distance and the adjusted Rand index for
  external clustering evaluation*, Brit. J. Math. Statist. Psych. 74 (2021), 203-231,
  [arXiv:1907.11505](https://arxiv.org/abs/1907.11505), cites Section 4 and remarks that the comparison becomes more
  intricate as the number `k` of objects taken at a time grows.
- A. J. Gates, *Unifying information-theoretic and pair-counting clustering similarity*, a preprint of 2025,
  [arXiv:2511.03000](https://arxiv.org/abs/2511.03000), builds indices from the probability that `k` objects drawn at
  random share a class. They count common classes, not the order information of Section 4.

No work was found that develops the index of Section 4 further.

### Formalizations

The search covered Mathlib, the Palomar registry, the index of the Archive of Formal Proofs, GitHub and the web. It
found no formalization of the Rand index, of the adjusted Rand index or of the expectation (2). The coverage of
Rocq is incomplete. Related ones, none of which was used:

- [ClusterGraphLean](https://github.com/JayLiu7319/ClusterGraphLean), in Lean 4, the companion of the preprint of Liu
  et al.: the least number of disagreements for given class sizes as a metric, its distortion bounds, and
  the guarantees of the approximation schemes, without their running times.
- J. Crall, *The MCC approaches the geometric mean of precision and recall as true negatives approach infinity*, a
  preprint of 2023, [arXiv:2305.00594](https://arxiv.org/abs/2305.00594), with a proof in Lean 4 of its title, on
  the index of Fowlkes and Mallows for a 2 × 2 table.

## 11. What's next

### Open directions

- **Indices of `k`-tuples.** The paper mentions the extension of Section 4 to `k`-tuples with `k ≥ 4` and does not
  pursue it (p. 217). The expectation is no obstacle. For scores `p̃` and `q̃` of the `k`-tuples `t` of distinct
  objects, `E(∑ p̃(t) q̃(ψ(t))) = ∑ p̃ ∑ q̃ / (n (n - 1) ⋯ (n - k + 1))`, since the image of a tuple is uniform. A score
  that sums to 0 for every partition gives an index with the expectation 0, and `∑ |p̃|` and `∑ |q̃|` are bounds that
  depend on the class sizes only. What remains is to find which of these scores have an interpretation as useful as
  that of concordant and discordant triples, and a formula in the cells of the table. Gates (2025) counts instead the
  `k`-tuples with a common class (Section 10).
- **The effect of the correction of Morey and Agresti.** The paper leaves open how much Eq. (6) changed the published
  comparisons of clustering methods (p. 201). Milligan and Cooper (1986) and Steinley and Brusco (2018) answer it in
  part (Section 10). For two partitions into `k` classes of the same size, the difference of (7) and (6)
  ([`equation7_sub_equation6`](../../Hubert1985/RandIndex/MoreyAgresti.lean#L57)) gives the index of Morey and Agresti
  the expectation `(k - 1) / (n - 1)` in place of 0, on paper. It is negligible for a fixed number of classes and many
  objects, and tends to `1 / s` for classes of a fixed size `s`. How the rankings of the published studies change needs
  their data.
- **The exact maximum.** The index with the exact maximum is the one that the paper writes on p. 212
  ([`normalized_max`](../../Hubert1985/MatrixComparison/Normalization.lean#L86)). It reaches 1 for all class sizes for which `T` is not constant, and is `0/0` for the others, such
  as `(3, 1)` and `(2, 2)`. The complexity of the maximum is settled, and its approximation is the subject of the
  preprints of December 2026 (Section 10). How far the adjusted Rand index (5) is from this index, as a function of the
  class sizes, is not known from this work.

### Simpler proofs

- The expectations of Section 3.3 and `E(Λ) = 0` follow from the uniform law of the image of a tuple of distinct objects
  under a random permutation. The factorial moments of a cell do too, without the hypergeometric law
  ([`External.FowlkesMallows1983.factorial_moment`](../../Hubert1985/External/FowlkesMallows1983/Moments.lean#L187), checked in Lean).
- `E(T)` needs only the pairs: a pair of objects goes to a uniform pair, which `V` places together with the
  probability `T_V / N`, so that `E(T) = T_U T_V / N`. Fowlkes and Mallows go through the second factorial
  moments of the cells. In Lean it is the argument of [`expect_crossProduct`](../../Hubert1985/MatrixComparison/Normalization.lean#L64), for all weights.

### The formalization

- The variance of `T`, and so of the adjusted Rand index (Fowlkes and Mallows 1983; Steinley, Brusco and Hubert 2016),
  can be proved from `factorial_moment`, which has all orders, with the joint moments of two cells added.
- The adjusted mutual information of Vinh, Epps and Bailey uses the same null model: [`table_law`](../../Hubert1985/MatrixComparison/Normalization.lean#L34) and [`nullMean`](../../palomar/Hubert1985/Challenge.lean#L171) apply to
  it.
- [`Hubert1985/Basic/`](../../Hubert1985/Basic) holds averages over the permutations of a finite type
  (`GroupTheory/PermExpect`) and over the maps with fibres of given sizes (`Combinatorics/FiberCount`),
  probabilities of a uniform choice (`Probability/UniformOn`) and least-squares lines (`Statistics/LeastSquares`). They
  belong in Mathlib, or in the root library once a second repository of the collection uses them. The number of maps
  with fibres of given sizes is in the root library, lean4-netsci
  (`NetworkScience/ForMathlib/Combinatorics/ClassCount.lean`).
- [`Hubert1985/External/FowlkesMallows1983/`](../../Hubert1985/External/FowlkesMallows1983) holds the law of the contingency
  table of two random partitions and its factorial moments, for other work on the comparison of partitions.
