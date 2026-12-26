module

public import Hubert1985.Basic.GroupTheory.PermExpect
public import Hubert1985.Defs

/-! # The expectation of the triple cross product (Hubert, Golledge, Costanzo and Gale 1985)

L. J. Hubert, R. G. Golledge, C. M. Costanzo and N. Gale, Order-dependent measures of correspondence
for comparing proximity matrices and related structures, in Measuring the Unmeasurable, eds.
P. Nijkamp and H. Leitner, Martinus Nijhoff, The Hague (1985).

Hubert and Arabie cite it (p. 215) for the expectation 0 of `Λ(ψ)`, for a random permutation `ψ`.
The statement is the one that they use, for arbitrary proximity matrices. The proof exchanges the
last two objects of a triple, which changes the sign of its order information. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985.HubertGolledgeCostanzoGale1985

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Hubert, Golledge, Costanzo, Gale (1985)** (`hgcg1985:mean`): the expectation of `Λ(ψ)` over
the random permutations `ψ` is 0, for all matrices `P` and `Q`. -/
theorem expect_tripleProduct (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, tripleProduct P Q ψ = 0 := by
  simp only [tripleProduct, expect_sum_comm, ← mul_expect]
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨h1, h2, -⟩ := (mem_filter.mp ht).2
  rw [show (𝔼 ψ : Equiv.Perm S, order Q (mapTriple ψ t)) = 0 from
    Equiv.Perm.expect_eq_zero_of_antisymm h1 h2 (fun a b c => order Q (a, b, c)) fun a b c => by
      rw [order, order, ← Real.sign_neg, neg_sub], mul_zero]

end Hubert1985.HubertGolledgeCostanzoGale1985
