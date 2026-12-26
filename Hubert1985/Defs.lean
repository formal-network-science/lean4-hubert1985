module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.UniformOn

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Hubert1985/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. `classSize` is
`NetworkScience.blockSize` (`classSize_eq_blockSize`, in `Hubert1985/RandIndex/PairTypes.lean`). -/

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
