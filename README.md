# Hubert, Arabie 1985 (the adjusted Rand index), in Lean

[![CI](https://github.com/formal-network-science/lean4-hubert1985/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-hubert1985/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Lawrence Hubert and Phipps Arabie (1985), "Comparing partitions", Journal of
Classification 2, 193-218, <https://doi.org/10.1007/BF01908075>. It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

How similar are two partitions of the same objects, such as the communities that two methods find in a
network? The Rand index counts the pairs of objects on which the partitions agree. Two random partitions
agree on many pairs too, so the paper subtracts the agreement expected by chance, for partitions drawn at
random with the given class sizes. The result is the adjusted Rand index. The paper then puts it in a wider
family, the cross products of two proximity matrices, and proposes a measure based on triples of objects.

The mathematical claims of the paper are stated and proved, those in running text included, with the results
that it cites. One claim is false, with no condition or reading that repairs it, and is replaced by a
counterexample: one of the four normalizations of the measure on triples is not corrected for chance (E5
below).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: the four types of object pairs, Tables 1 and 2, Eq. (1), the raw indices | proved; the raw indices do lie within fixed bounds (E1) |
| Section 2.1: corrections for chance, Eqs. (2) to (5) | proved; the pairs of types (iii) and (iv) lead to the adjusted Rand index when they are taken together (E2) |
| Section 2.2: the correction of Morey and Agresti, Eqs. (6) and (7), Table 3 | proved |
| Sections 3 and 3.1: proximity matrices, regression, chi-square and `τ_b`, Eqs. (8) to (17) | proved, for class sizes with which the weights are defined |
| Sections 3.2 and 3.3: the random permutation, expectations, normalization | proved |
| Section 4: object triples, Eqs. (18) to (21), the bounds (i) to (iv) | proved; the index with the bound (ii) is not corrected for chance (E5) |
| Tests of significance, complexity, history | not formalized ([`REPORT.md`](docs/Hubert1985/REPORT.md), Section 9) |

## Main results

The theorems are in the Challenge, [`palomar/Hubert1985/Challenge.lean`](palomar/Hubert1985/Challenge.lean),
with their definitions, among them [`cell`](palomar/Hubert1985/Challenge.lean#L111), [`nullMean`](palomar/Hubert1985/Challenge.lean#L171), [`corrected`](palomar/Hubert1985/Challenge.lean#L176), [`adjustedRand`](palomar/Hubert1985/Challenge.lean#L180), [`crossProduct`](palomar/Hubert1985/Challenge.lean#L201), `con` and
`dis`. `U` and `V` are the partitions, `n_{ij}` the cells of their contingency table, and `N = C(n, 2)`.

| Paper | Lean | Statement |
| --- | --- | --- |
| Table 2, Eq. (1) | [`equation1`](Hubert1985/RandIndex/PairTypes.lean#L251), [`table2_typeI`](Hubert1985/RandIndex/PairTypes.lean#L224) | the numbers of object pairs of the four types, and of agreements `A`, from the cells |
| Eq. (2) | [`equation2`](Hubert1985/RandIndex/Chance.lean#L48) | the expected number of pairs that both partitions place together is `∑ C(n_{i.}, 2) ∑ C(n_{.j}, 2) / N` |
| Eq. (3) | [`equation3`](Hubert1985/RandIndex/Chance.lean#L84) | the expectation of the Rand index `A / N` |
| Eqs. (4), (5) | [`equation5`](Hubert1985/RandIndex/Chance.lean#L140), [`adjustedRand_le_one`](Hubert1985/RandIndex/Chance.lean#L253), [`nullMean_adjustedRand`](Hubert1985/RandIndex/Chance.lean#L266) | the adjusted Rand index is the Rand index corrected for chance; it is at most 1, and its expectation is 0 |
| Section 2.2 | [`equation7`](Hubert1985/RandIndex/MoreyAgresti.lean#L39), [`equation7_sub_equation6`](Hubert1985/RandIndex/MoreyAgresti.lean#L57) | the expectation of `∑ n_{ij}²`, and its difference from the value of Morey and Agresti |
| Eq. (10) | [`equation10`](Hubert1985/MatrixComparison/CrossProduct.lean#L83) | the cross product of two weighted matrices, from the cells |
| Section 3.0.2 | [`regression_bQP`](Hubert1985/MatrixComparison/Regression.lean#L133), [`bQP_eq_corrected`](Hubert1985/MatrixComparison/Regression.lean#L175) | the regression coefficients between the 0-1 matrices are indices corrected for chance |
| Eqs. (15), (17) | [`equation15`](Hubert1985/MatrixComparison/ChiSquare.lean#L264), [`equation17`](Hubert1985/MatrixComparison/ChiSquare.lean#L310) | the chi-square statistic and `τ_b` are linear transformations of cross products |
| Section 3.2 | [`table_law`](Hubert1985/MatrixComparison/Normalization.lean#L34), [`nullMean_eq_expect_perm`](Hubert1985/RandIndex/NullModel.lean#L36) | a random permutation gives the table the generalized hypergeometric distribution, like two random partitions |
| Section 3.3 | [`expect_crossProduct`](Hubert1985/MatrixComparison/Normalization.lean#L64), [`expect_chiSquare`](Hubert1985/MatrixComparison/Normalization.lean#L241), [`expect_tauB`](Hubert1985/MatrixComparison/Normalization.lean#L265) | the expectations of the cross product, of chi-square and of `τ_b` |
| Eqs. (18) to (20) | [`equation18`](Hubert1985/ObjectTriples/Counts.lean#L98), [`equation19`](Hubert1985/ObjectTriples/Counts.lean#L276), [`equation20`](Hubert1985/ObjectTriples/Counts.lean#L403) | concordant minus discordant triples, `Con - Dis`, from the cells |
| Section 4.1 | [`expect_con_sub_dis`](Hubert1985/ObjectTriples/Normalization.lean#L26) | the expectation of `Con - Dis` is 0 |
| Section 4.2 | [`abs_index_le_one`](Hubert1985/ObjectTriples/Normalization.lean#L351), [`probability_i`](Hubert1985/ObjectTriples/Normalization.lean#L108), [`expect_index`](Hubert1985/ObjectTriples/Normalization.lean#L370), [`expect_index_ii`](Hubert1985/ObjectTriples/Normalization.lean#L382) | the four normalized indices are between -1 and 1 and are differences of probabilities; three of them have the expectation 0, and the fourth has not |

## What the audit found

| | Finding |
| --- | --- |
| E5 | `(Con - Dis) / (Con + Dis)` is not corrected for chance: its expectation is `-1/3` for three objects with the class sizes `(2, 1)` in both partitions, and it depends on the class sizes |
| E2 | "type (iii) or (iv) object pairs" has to mean the pairs of both types: those of type (iii) alone, or of type (iv) alone, lead to `1/6` and `1/11` for the paper's example, where the adjusted Rand index is `2/17` |
| E3 | the geometric mean of two corrected indices, which the paper identifies with the correlation, is its absolute value: it loses the sign |
| E4 | the measure on triples, printed as a sum over all triples in Section 4.1, has to be over distinct objects |
| E1 | the raw indices do lie within fixed bounds; the class sizes decide whether the bounds are reached |

The full list, with the evidence, is in [`REPORT.md`](docs/Hubert1985/REPORT.md), Sections 3 to 5. The proofs
follow the arguments that the paper gives, with differences in detail (its Section 7).

## Trust

- `lake build` succeeds, with `sorry` only in the Challenge, whose statements the Solution proves. There is no
  axiom beyond Lean's [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](scripts/Audit.lean) checks every
  declaration of the library.
- [`scripts/route_check.py`](scripts/route_check.py) compares the results that each proof uses with those that the paper's argument
  uses.
- Agents independent of the writer checked the statements, the proofs, the findings and the report against the
  pages of the paper. No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [NetworkScience](https://github.com/formal-network-science/lean4-netsci), the root library of the
  collection: the sizes of the blocks of a partition, and the number of maps with fibres of given
  sizes.
- [NetSciCommunityDetection](https://github.com/formal-network-science/lean4-netsci-community-detection), the
  library of the hub. The proofs use nothing from it.

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Palomar

The submission is in [`palomar/Hubert1985/`](palomar/Hubert1985): the Challenge, the Solution, the
configuration of Comparator and the metadata. To replay the proofs with Comparator (it needs bubblewrap):

```sh
lake env lake comparator --config=palomar/Hubert1985/comparator.json
```

## Layout

| Directory | Content |
| --- | --- |
| [`Hubert1985/`](Hubert1985) | the library: `Defs.lean`, then `RandIndex/` (Section 2), `MatrixComparison/` (Section 3) and `ObjectTriples/` (Section 4) |
| [`Hubert1985/Basic/`](Hubert1985/Basic) | general mathematics: averages over permutations and over the maps with fibres of given sizes, uniform probabilities, least-squares lines |
| [`Hubert1985/External/`](Hubert1985/External) | the results the paper cites, one directory per source |
| [`palomar/Hubert1985/`](palomar/Hubert1985) | the Challenge, the Solution and the metadata |
| [`docs/Hubert1985/`](docs/Hubert1985) | the audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | the audit and the checks that CI runs |

## Related work and credits

- The report's Section 10 places the paper in the literature: the Rand index before it, and what is known about
  the adjusted Rand index since.
- Maintainer: The-Anh Vu-Le, who asked for the formalization. Claude Code with the model Claude Opus 5.6 wrote
  it in December 2026, with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Hubert1985/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
