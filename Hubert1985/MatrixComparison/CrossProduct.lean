module

public import Hubert1985.RandIndex.PairTypes
public import Hubert1985.RandIndex.NullModel
public import NetworkScience.ForMathlib.Combinatorics.ClassCount

/-! # Sections 3.0.1 and 3.1: the cross-product index of two proximity matrices

The number of ordered object pairs of type (i) as the cross product of two 0-1 matrices (Eqs. (8)
and (9)), and its generalization to weighted matrices (Eqs. (10), (11) and (13)).

The rows of `P` are the objects, with the class labels `u`. The rows of `Q` have the class labels
`w`, and the permutation `ψ` matches the rows of `P` to those of `Q`: the partition `V` that it
defines is `w ∘ ψ`, and the contingency table is `cell u (w ∘ ψ)`. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq S] in
/-- **Section 3.0.1** (`psi0`): when the rows of `Q` are the objects reordered to be consistent with
the partition `V`, that is, when their labels `w` have the class sizes of `V`, there is a
permutation `ψ₀` that matches the rows of `P` and `Q`. -/
theorem exists_matching (v w : S → κ) (h : classSize w = classSize v) :
    ∃ ψ₀ : Equiv.Perm S, w ∘ ψ₀ = v :=
  Equiv.Perm.exists_comp_eq fun j => (congrFun h j).symm

omit [DecidableEq ι] in
theorem crossProduct_eq_sum_offDiag (u : S → ι) (p : ι → ι → ℝ) (Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u p) Q ψ =
      ∑ x ∈ univ.offDiag, p (u x.1) (u x.2) * Q (ψ x.1) (ψ x.2) := by
  rw [crossProduct, ← Fintype.sum_prod_type' fun r s => proximity u p r s * Q (ψ r) (ψ s)]
  symm
  rw [← sum_subset (subset_univ (univ : Finset S).offDiag)]
  · refine sum_congr rfl fun x hx => ?_
    rw [proximity, ite_eq_right (by simpa using hx)]
  · intro x _ hx
    rw [proximity, ite_eq_left (by simpa using hx), zero_mul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem crossProduct_proximity (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ)
    (ψ : Equiv.Perm S) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ x ∈ univ.offDiag, p (u x.1) (u x.2) * q ((w ∘ ψ) x.1) ((w ∘ ψ) x.2) := by
  rw [crossProduct_eq_sum_offDiag]
  refine sum_congr rfl fun x hx => ?_
  rw [proximity, ite_eq_right (by simpa using hx)]
  rfl

/-- **Eqs. (8) and (9)** (`eq8-9`): the number of ordered object pairs that (8) counts, for the 0-1
matrices of Table 4: those placed in the same class in `U` and in the same class in `V`. -/
theorem crossProduct_same_eq_card (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u same) (proximity w same) ψ =
      #{x ∈ (univ : Finset S).offDiag | u x.1 = u x.2 ∧ (w ∘ ψ) x.1 = (w ∘ ψ) x.2} := by
  rw [crossProduct_proximity, ← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  rw [same, same, ite_and]
  split_ifs <;> simp

variable [Fintype ι] [Fintype κ]

omit [DecidableEq κ] [Fintype κ] in
/-- A sum over the ordered pairs of distinct objects of a function of their classes. -/
theorem sum_offDiag_apply (u : S → ι) (p : ι → ι → ℝ) :
    ∑ x ∈ univ.offDiag, p (u x.1) (u x.2) =
      ∑ i, ∑ i', (classSize u i : ℝ) * classSize u i' * p i i' - ∑ i, classSize u i * p i i := by
  have h1 : ∑ x ∈ (univ : Finset S).offDiag, p (u x.1) (u x.2) + ∑ r, p (u r) (u r) =
      ∑ r, ∑ s, p (u r) (u s) := by
    rw [← Fintype.sum_prod_type' fun r s => p (u r) (u s), ← univ_product_univ,
      ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag, add_comm]
  rw [eq_sub_iff_add_eq, ← sum_apply_eq u fun i => p i i, h1]
  rw [sum_congr rfl fun r _ => sum_apply_eq u fun i' => p (u r) i',
    sum_apply_eq u fun i => ∑ i', (classSize u i' : ℝ) * p i i']
  simp only [mul_sum, mul_assoc]

/-- **Eq. (10)** (`eq10`): for the matrices of Table 5, with the weights `p̄_{ii'}` and `q̄_{jj'}`,
`Γ(ψ) = ∑ n_{ij} n_{i'j'} p̄_{ii'} q̄_{jj'} - ∑ n_{ij} p̄_{ii} q̄_{jj}`. -/
theorem equation10 (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ i, ∑ i', ∑ j, ∑ j', (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i' j' * p i i' * q j j' -
        ∑ i, ∑ j, cell u (w ∘ ψ) i j * p i i * q j j := by
  rw [crossProduct_proximity]
  have h := sum_offDiag_apply (fun x => (u x, (w ∘ ψ) x)) fun a b => p a.1 b.1 * q a.2 b.2
  simp only [Fintype.sum_prod_type, ← cell_eq_classSize] at h
  rw [h]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [mul_assoc]
  · simp only [mul_assoc]

theorem sum_eq_add_sum_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ b, f b = f a + ∑ b with b ≠ a, f b := by
  rw [filter_ne', add_sum_erase _ _ (mem_univ a)]

/-- **Section 3.1** (`eq10`), four components: (10) is the sum of the weighted contributions from
the object pairs of the types (i), (ii), (iii) and (iv). -/
theorem equation10_components (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ)
    (ψ : Equiv.Perm S) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) * p i i * q j j +
      ∑ i, ∑ i' with i' ≠ i, ∑ j, ∑ j' with j' ≠ j,
        (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i' j' * p i i' * q j j' +
      ∑ i, ∑ i' with i' ≠ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i' j * p i i' * q j j +
      ∑ i, ∑ j, ∑ j' with j' ≠ j,
        (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i j' * p i i * q j j' := by
  rw [equation10]
  generalize cell u (w ∘ ψ) = n
  have h : ∀ i i', ∑ j, ∑ j', (n i j : ℝ) * n i' j' * p i i' * q j j' =
      ∑ j, (n i j : ℝ) * n i' j * p i i' * q j j +
        ∑ j, ∑ j' with j' ≠ j, (n i j : ℝ) * n i' j' * p i i' * q j j' := fun i i' => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_eq_add_sum_ne j _
  have h2 : ∑ i, ∑ i', ∑ j, ∑ j', (n i j : ℝ) * n i' j' * p i i' * q j j' =
      ∑ i, (∑ j, (n i j : ℝ) * n i j * p i i * q j j +
        ∑ j, ∑ j' with j' ≠ j, (n i j : ℝ) * n i j' * p i i * q j j') +
      ∑ i, (∑ i' with i' ≠ i, ∑ j, (n i j : ℝ) * n i' j * p i i' * q j j +
        ∑ i' with i' ≠ i, ∑ j, ∑ j' with j' ≠ j, (n i j : ℝ) * n i' j' * p i i' * q j j') := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_add_sum_ne i, h, ← sum_add_distrib (s := {i' | i' ≠ i})]
    simp only [h]
  have h3 : ∑ i, ∑ j, (n i j : ℝ) * (n i j - 1) * p i i * q j j =
      ∑ i, ∑ j, (n i j : ℝ) * n i j * p i i * q j j - ∑ i, ∑ j, n i j * p i i * q j j := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h2, h3, sum_add_distrib, sum_add_distrib]
  ring

omit [DecidableEq S] in
theorem two_mul_withinBoth (u : S → ι) (v : S → κ) :
    2 * withinBoth u v = ∑ i, ∑ j, (cell u v i j : ℝ) * (cell u v i j - 1) := by
  rw [← typeI_eq, table2_typeI]; ring

/-- The components (ii) to (iv) of (10) are zero when the weights are zero off the diagonals. -/
theorem crossProduct_diagonal (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ)
    (ψ : Equiv.Perm S) (hp : ∀ i i', i ≠ i' → p i i' = 0) (hq : ∀ j j', j ≠ j' → q j j' = 0) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) * p i i * q j j := by
  rw [equation10_components]
  have h1 : ∀ i, ∀ i' ∈ ({i' | i' ≠ i} : Finset ι), p i i' = 0 := fun i i' h =>
    hp i i' (mem_filter.mp h).2.symm
  have h2 : ∀ j, ∀ j' ∈ ({j' | j' ≠ j} : Finset κ), q j j' = 0 := fun j j' h =>
    hq j j' (mem_filter.mp h).2.symm
  rw [sum_eq_zero (s := univ) (f := fun i => ∑ i' with i' ≠ i, ∑ j, ∑ j' with j' ≠ j, _)
      fun i _ => sum_eq_zero fun i' hi' => sum_eq_zero fun j _ => sum_eq_zero fun j' _ => by
        rw [h1 i i' hi', mul_zero, zero_mul],
    sum_eq_zero (s := univ) (f := fun i => ∑ i' with i' ≠ i, ∑ j, _)
      fun i _ => sum_eq_zero fun i' hi' => sum_eq_zero fun j _ => by
        rw [h1 i i' hi', mul_zero, zero_mul],
    sum_eq_zero (s := univ) (f := fun i => ∑ j, ∑ j' with j' ≠ j, _)
      fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun j' hj' => by
        rw [h2 j j' hj', mul_zero]]
  ring

/-- **Eq. (11)** (`eq11`): when `p̄_{ii'}` and `q̄_{jj'}` are zero unless `i = i'` and `j = j'`,
`Γ(ψ) = ∑ n_{ij} (n_{ij} - 1) p̄_{ii} q̄_{jj}`. -/
theorem equation11 (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) (ψ : Equiv.Perm S)
    (hp : ∀ i i', i ≠ i' → p i i' = 0) (hq : ∀ j j', j ≠ j' → q j j' = 0) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) * p i i * q j j :=
  crossProduct_diagonal u w p q ψ hp hq

/-- **Eqs. (8) and (9)** (`eq8-9`): for the 0-1 matrices of Table 4, the cross-product index
`Γ(ψ₀) = ∑ p_{rs} q_{ψ₀(r)ψ₀(s)}` is `∑ n_{ij} (n_{ij} - 1)`, twice the number of object pairs of
type (i). -/
theorem equation9 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u same) (proximity w same) ψ =
      ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) := by
  rw [crossProduct_diagonal u w same same ψ (fun i i' h => ite_eq_right h)
    fun j j' h => ite_eq_right h]
  simp [same]

theorem crossProduct_same (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u same) (proximity w same) ψ = 2 * withinBoth u (w ∘ ψ) := by
  rw [equation9, two_mul_withinBoth]

/-- **Eq. (13)** (`eq13`): when `p̄_{ii'}` is zero unless `i = i'` and `q̄_{jj'}` is zero unless
`j ≠ j'`, only weighted object pairs of type (iv) are considered:
`Γ(ψ) = ∑_{j ≠ j'} ∑_i n_{ij} n_{ij'} p̄_{ii} q̄_{jj'}`. -/
theorem equation13 (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) (ψ : Equiv.Perm S)
    (hp : ∀ i i', i ≠ i' → p i i' = 0) (hq : ∀ j, q j j = 0) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ i, ∑ j, ∑ j' with j' ≠ j,
        (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i j' * p i i * q j j' := by
  rw [equation10_components]
  have h1 : ∀ i, ∀ i' ∈ ({i' | i' ≠ i} : Finset ι), p i i' = 0 := fun i i' h =>
    hp i i' (mem_filter.mp h).2.symm
  rw [sum_eq_zero (s := univ) (f := fun i => ∑ i' with i' ≠ i, ∑ j, ∑ j' with j' ≠ j, _)
      fun i _ => sum_eq_zero fun i' hi' => sum_eq_zero fun j _ => sum_eq_zero fun j' _ => by
        rw [h1 i i' hi', mul_zero, zero_mul],
    sum_eq_zero (s := univ) (f := fun i => ∑ i' with i' ≠ i, ∑ j, _)
      fun i _ => sum_eq_zero fun i' hi' => sum_eq_zero fun j _ => by
        rw [h1 i i' hi', mul_zero, zero_mul]]
  simp [hq]

omit [DecidableEq S] in
/-- The two partitions can change places in the cross-product index. -/
theorem crossProduct_comm (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    crossProduct P Q ψ = crossProduct Q P ψ⁻¹ := by
  rw [crossProduct, crossProduct]
  refine Fintype.sum_equiv ψ _ _ fun r => Fintype.sum_equiv ψ _ _ fun s => ?_
  simp [mul_comm]

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
theorem cell_inv (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (i : ι) (j : κ) :
    cell w (u ∘ (ψ⁻¹ : Equiv.Perm S)) j i = cell u (w ∘ ψ) i j := by
  rw [cell_comm]
  have := congrFun (congrFun (cell_comp_comp u w ψ⁻¹ 1) i) j
  rw [inv_inv, one_mul] at this
  exact this

/-- **Eq. (13)** (`eq13`): the version of (13) with the weighted object pairs of type (iii) only. -/
theorem equation13_typeIII (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ)
    (ψ : Equiv.Perm S) (hp : ∀ i, p i i = 0) (hq : ∀ j j', j ≠ j' → q j j' = 0) :
    crossProduct (proximity u p) (proximity w q) ψ =
      ∑ j, ∑ i, ∑ i' with i' ≠ i,
        (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i' j * p i i' * q j j := by
  rw [crossProduct_comm, equation13 w u q p ψ⁻¹ hq hp]
  simp only [cell_inv]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring

end Hubert1985
