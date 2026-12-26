module

public import Hubert1985.External.FowlkesMallows1983.Moments
public import Hubert1985.RandIndex.PairTypes

/-! # The null model

Section 2.1 picks the two partitions at random, subject to having the class sizes of `U` and `V`, and
Section 3.2 picks a permutation of the objects at random. Both give the contingency table the same
law (`nullMean_eq_expect_perm`), the one of Fowlkes and Mallows (1983). -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
theorem cell_comp_comp (u : S → ι) (v : S → κ) (σ ψ : Equiv.Perm S) :
    cell (u ∘ σ) (v ∘ ψ) = cell u (v ∘ (ψ * σ⁻¹ : Equiv.Perm S)) :=
  External.FowlkesMallows1983.matching_comp_comp u v σ ψ

omit [DecidableEq S] [Fintype ι] in
theorem classSize_comp (u : S → ι) (σ : Equiv.Perm S) : classSize (u ∘ σ) = classSize u :=
  External.FowlkesMallows1983.size_comp u σ

theorem nullModel_nonempty (u : S → ι) (v : S → κ) : (nullModel u v).Nonempty :=
  ⟨(u, v), by simp [nullModel]⟩

/-- **Section 3.2** (`sec3.2-partitions`): the null model is an average over the permutations of the
rows: the table of a random pair of partitions has the law of the table of `U` and `V ∘ ψ`. -/
theorem nullMean_eq_expect_perm (u : S → ι) (v : S → κ) (F : (ι → κ → ℕ) → ℝ) :
    nullMean u v (fun u' v' => F (cell u' v')) = 𝔼 ψ : Equiv.Perm S, F (cell u (v ∘ ψ)) :=
  External.FowlkesMallows1983.expect_eq_expect_perm u v F

/-- The factorial moments of the cells, by Fowlkes and Mallows. -/
theorem nullMean_descFactorial (u : S → ι) (v : S → κ) (p : ℕ) (i : ι) (j : κ) :
    nullMean u v (fun u' v' => ((cell u' v' i j).descFactorial p : ℝ)) =
      ((classSize u i).descFactorial p : ℝ) * (classSize v j).descFactorial p /
        (Fintype.card S).descFactorial p :=
  External.FowlkesMallows1983.factorial_moment u v p i j

/-- The expectation of `∑ n_{ij} (n_{ij} - 1)`, by Fowlkes and Mallows. -/
theorem nullMean_sum_descFactorial (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ∑ i, ∑ j, ((cell u' v' i j).descFactorial 2 : ℝ)) =
      (∑ i, ((classSize u i).descFactorial 2 : ℝ)) *
        (∑ j, ((classSize v j).descFactorial 2 : ℝ)) / (Fintype.card S).descFactorial 2 :=
  External.FowlkesMallows1983.mean_T u v

end Hubert1985
