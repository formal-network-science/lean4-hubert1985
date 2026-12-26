module

public import Hubert1985.Basic.GroupTheory.PermExpect
public import Mathlib.Basic.Real.Sign

/-! # The expectation of the triple cross product (Hubert, Golledge, Costanzo and Gale 1985)

L. J. Hubert, R. G. Golledge, C. M. Costanzo and N. Gale, Order-dependent measures of correspondence
for comparing proximity matrices and related structures, in Measuring the Unmeasurable, eds.
P. Nijkamp and H. Leitner, Martinus Nijhoff, The Hague (1985).

Hubert and Arabie cite it (p. 215) for the expectation 0 of `Λ(ψ)`, for a random permutation `ψ`.
The chapter was not read. The statement is the one that they use, over triples of distinct objects,
a condition that they omit on p. 215, and for arbitrary proximity matrices. The proof is the
formalization's own: it exchanges the last two objects of a triple, which changes the sign of its
order information. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace External.HubertGolledgeCostanzoGale1985

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Hubert, Golledge, Costanzo, Gale (1985)** (`hgcg1985:mean`): for all matrices `P` and `Q`, the
expectation over the random permutations `ψ` of
`Λ(ψ) = ∑ sign(p_{rs} - p_{rt}) sign(q_{ψ(r)ψ(s)} - q_{ψ(r)ψ(t)})`, the sum over the triples
`(r, s, t)` of distinct objects, is 0. -/
theorem expect_tripleProduct (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, ∑ x : S × S × S with x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2,
      Real.sign (P x.1 x.2.1 - P x.1 x.2.2) *
        Real.sign (Q (ψ x.1) (ψ x.2.1) - Q (ψ x.1) (ψ x.2.2)) = 0 := by
  simp only [expect_sum_comm, ← mul_expect]
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨h1, h2, -⟩ := (mem_filter.mp hx).2
  rw [Equiv.Perm.expect_eq_zero_of_antisymm h1 h2
    (fun a b c => Real.sign (Q a b - Q a c)) fun a b c => by rw [← Real.sign_neg, neg_sub],
    mul_zero]

end External.HubertGolledgeCostanzoGale1985
