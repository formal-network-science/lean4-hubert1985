module

public import Hubert1985.Basic.Probability.UniformOn
public import Hubert1985.RandIndex.PairTypes
public import Mathlib.Analysis.Real.Sqrt

/-! # Section 2: the raw indices as probabilities

Rand's index, its complement and their difference, Wallace's two indices and the measure of Fowlkes
and Mallows, for a pair of objects picked at random; and the bounds they lie within. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq ι] [DecidableEq κ]

theorem card_pairs : (#(pairs S) : ℝ) = numPairs S := by
  rw [pairs, card_powersetCard, card_univ, numPairs]

theorem card_agree (u : S → ι) (v : S → κ) :
    #{p ∈ pairs S | (Together u p ↔ Together v p)} = agreements u v := by
  classical
  rw [agreements, typeI, typeII, ← card_union_of_disjoint, ← filter_or]
  · congr 1
    exact filter_congr fun p _ => iff_iff_and_or_not_and_not
  · exact disjoint_filter.mpr fun p _ h h' => h'.1 h.1

theorem card_not_agree (u : S → ι) (v : S → κ) :
    #{p ∈ pairs S | ¬ (Together u p ↔ Together v p)} = disagreements u v := by
  have h1 : #{p ∈ pairs S | (Together u p ↔ Together v p)} +
      #{p ∈ pairs S | ¬ (Together u p ↔ Together v p)} = #(pairs S) :=
    card_filter_add_card_filter_not _
  have h2 := agreements_add_disagreements u v
  have h3 : #(pairs S) = (Fintype.card S).choose 2 := by rw [pairs, card_powersetCard, card_univ]
  rw [card_agree] at h1
  omega

/-- **Section 2** (`sec2-prob`): Rand's index `A / C(n, 2)` is the probability that `U` and `V`
agree on a pair of objects picked at random. -/
theorem rand_eq_probability (u : S → ι) (v : S → κ) :
    (uniformOn (pairs S : Set (Finset S))).real {p | Together u p ↔ Together v p} =
      agreements u v / numPairs S := by
  rw [uniformOn_real_setOf, card_agree, card_pairs]

/-- **Section 2** (`sec2-prob`): `D / C(n, 2)` is the complementary probability, that of a
disagreement. -/
theorem disagreement_eq_probability (u : S → ι) (v : S → κ) :
    (uniformOn (pairs S : Set (Finset S))).real {p | ¬ (Together u p ↔ Together v p)} =
      disagreements u v / numPairs S := by
  rw [uniformOn_real_setOf, card_not_agree, card_pairs]

/-- **Section 2** (`sec2-prob`): `(A - D) / C(n, 2)` is the difference between the probability of an
agreement and that of a disagreement. -/
theorem difference_eq_probability (u : S → ι) (v : S → κ) :
    (uniformOn (pairs S : Set (Finset S))).real {p | Together u p ↔ Together v p} -
        (uniformOn (pairs S : Set (Finset S))).real {p | ¬ (Together u p ↔ Together v p)} =
      ((agreements u v : ℝ) - disagreements u v) / numPairs S := by
  rw [rand_eq_probability, disagreement_eq_probability, sub_div]

variable [Fintype ι] [Fintype κ]

/-- **Section 2** (`sec2-wallace`): Wallace's first index is the probability that a pair of objects
picked at random is within the same class in `V`, given that it is within the same class in `U`. -/
theorem wallace_eq_probability (u : S → ι) (v : S → κ) :
    ((uniformOn (pairs S : Set (Finset S)))[|{p | Together u p}]).real {p | Together v p} =
      withinBoth u v / within u := by
  rw [cond_uniformOn_real_setOf, card_filter_together_cast, ← typeI_eq, typeI]

/-- **Section 2** (`sec2-wallace`): Wallace's second index, with `V` as the conditionalizing
standard. -/
theorem wallace_eq_probability' (u : S → ι) (v : S → κ) :
    ((uniformOn (pairs S : Set (Finset S)))[|{p | Together v p}]).real {p | Together u p} =
      withinBoth u v / within v := by
  rw [cond_uniformOn_real_setOf, card_filter_together_cast, ← typeI_eq, typeI]
  simp only [and_comm]

/-- **Section 2** (`sec2-fm`): the measure of Fowlkes and Mallows is the geometric mean of the two
indices of Wallace. -/
theorem fowlkesMallows_eq_geometric_mean (u : S → ι) (v : S → κ) :
    withinBoth u v / √(within u * within v) =
      √(withinBoth u v / within u * (withinBoth u v / within v)) := by
  rw [div_mul_div_comm, Real.sqrt_div' _ (mul_nonneg (within_nonneg u) (within_nonneg v)),
    Real.sqrt_mul_self (withinBoth_nonneg u v)]

end Hubert1985
