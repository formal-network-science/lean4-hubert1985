module

public import Hubert1985.MatrixComparison.ChiSquare
public import Hubert1985.RandIndex.Chance
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Sections 3.2 and 3.3: the sampling distribution and the normalization of the index

The permutation `ψ` that matches the rows of `P` and `Q` is selected at random from all `n!`
possibilities. -/

@[expose] public section

open Finset
open scoped BigOperators Nat

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ### Section 3.2: significance testing -/

omit [DecidableEq S] in
/-- **Section 3.2** (`sec3.2-margins`): each permutation `ψ` induces a contingency table that has
the same row and column totals as the original. -/
theorem table_margins (u : S → ι) (w : S → κ) (ψ₀ ψ : Equiv.Perm S) :
    (∀ i, ∑ j, cell u (w ∘ ψ) i j = ∑ j, cell u (w ∘ ψ₀) i j) ∧
      ∀ j, ∑ i, cell u (w ∘ ψ) i j = ∑ i, cell u (w ∘ ψ₀) i j := by
  simp only [table1_row, table1_column, classSize_comp, implies_true, and_self]

/-- **Section 3.2** (`sec3.2-law`): the table that a random permutation induces has the generalized
hypergeometric distribution. -/
theorem table_law (u : S → ι) (w : S → κ) (t : ι → κ → ℕ)
    (hrow : ∀ i, ∑ j, t i j = classSize u i) (hcol : ∀ j, ∑ i, t i j = classSize w j) :
    (𝔼 ψ : Equiv.Perm S, if cell u (w ∘ ψ) = t then (1 : ℝ) else 0) =
      (∏ i, ((classSize u i)! : ℝ)) * (∏ j, ((classSize w j)! : ℝ)) /
        ((Fintype.card S)! * ∏ i, ∏ j, ((t i j)! : ℝ)) := by
  rw [← nullMean_eq_expect_perm u w fun c => if c = t then 1 else 0]
  exact External.FowlkesMallows1983.hypergeometric_law u w t hrow hcol

/-- The cross-product index is a function of the contingency table. -/
theorem crossProduct_congr (u u' : S → ι) (w w' : S → κ) (ψ ψ' : Equiv.Perm S) (p : ι → ι → ℝ)
    (q : κ → κ → ℝ) (h : cell u (w ∘ ψ) = cell u' (w' ∘ ψ')) :
    crossProduct (proximity u p) (proximity w q) ψ =
      crossProduct (proximity u' p) (proximity w' q) ψ' := by
  rw [equation10, equation10, h]

/-- **Section 3.2** (`sec3.2-partitions`): the distribution of the index `Γ(ψ)` for a random
permutation is its distribution for two random partitions of `S` that have the class sizes of `U`
and `V`: every function `G` of the index has the same mean. -/
theorem index_law (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) (G : ℝ → ℝ) :
    nullMean u w (fun u' v' => G (crossProduct (proximity u' p) (proximity v' q) 1)) =
      𝔼 ψ : Equiv.Perm S, G (crossProduct (proximity u p) (proximity w q) ψ) := by
  have h := nullMean_eq_expect_perm u w fun c => G (∑ i, ∑ i', ∑ j, ∑ j',
    (c i j : ℝ) * c i' j' * p i i' * q j j' - ∑ i, ∑ j, c i j * p i i * q j j)
  simp only [equation10]
  exact h

/-! ### Section 3.3: normalization of indices -/

/-- **Section 3.3** (`sec3.3-mean`): the expectation of the index is `E(Γ(ψ)) = (∑ n_{i.} n_{i'.}
p̄_{ii'} - ∑ n_{i.} p̄_{ii}) (∑ n_{.j} n_{.j'} q̄_{jj'} - ∑ n_{.j} q̄_{jj}) / (n (n - 1))`. -/
theorem expect_crossProduct (u : S → ι) (w : S → κ) (p : ι → ι → ℝ) (q : κ → κ → ℝ) :
    𝔼 ψ : Equiv.Perm S, crossProduct (proximity u p) (proximity w q) ψ =
      1 / ((Fintype.card S : ℝ) * (Fintype.card S - 1)) *
        (∑ i, ∑ i', (classSize u i : ℝ) * classSize u i' * p i i' - ∑ i, classSize u i * p i i) *
        (∑ j, ∑ j', (classSize w j : ℝ) * classSize w j' * q j j' -
          ∑ j, classSize w j * q j j) := by
  simp only [crossProduct_proximity, expect_sum_comm, ← mul_expect]
  rw [sum_congr rfl fun x hx => by
    rw [show (𝔼 ψ : Equiv.Perm S, q ((w ∘ ψ) x.1) ((w ∘ ψ) x.2)) = _ from
      Equiv.Perm.expect_apply_apply (by simpa using hx) fun a b => q (w a) (w b)], ← sum_mul,
    sum_offDiag_apply, sum_offDiag_apply]
  ring

/-- **Section 3.3** (`sec3.3-normalized`): whatever the bound that takes the place of the maximum,
the expectation of a normalized index is 0. -/
theorem expect_corrected {P Q : S → S → ℝ} (bound : ℝ) :
    𝔼 ψ : Equiv.Perm S, corrected (crossProduct P Q ψ) bound
      (𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) = 0 := by
  simp only [corrected, ← expect_div, expect_sub_distrib, Fintype.expect_const, sub_self, zero_div]

/-- **Section 3.3** (`sec3.3-normalized`): the general form of a normalized index, with the maximum
of `Γ(ψ)` over the permutations, is at most 1. -/
theorem normalized_max (P Q : S → S → ℝ) (ψ₀ : Equiv.Perm S) :
    corrected (crossProduct P Q ψ₀) (⨆ ψ : Equiv.Perm S, crossProduct P Q ψ)
      (𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) ≤ 1 := by
  have hb : BddAbove (Set.range fun ψ : Equiv.Perm S => crossProduct P Q ψ) :=
    (Set.finite_range _).bddAbove
  have h : (𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) ≤ ⨆ ψ : Equiv.Perm S, crossProduct P Q ψ :=
    expect_le univ_nonempty fun ψ _ => le_ciSup hb ψ
  rw [corrected]
  exact div_le_one_of_le₀ (by linarith [le_ciSup hb ψ₀]) (by linarith)

/-- **Section 3.3** (`sec3.3-normalized`): when small values of the index are to be keyed
positively, the maximum is replaced by the minimum: `(E(Γ(ψ)) - Γ(ψ₀)) / (E(Γ(ψ)) - min Γ(ψ))`,
which is the form (4) with the minimum in place of the maximum, and is at most 1. -/
theorem normalized_min (P Q : S → S → ℝ) (ψ₀ : Equiv.Perm S) :
    ((𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) - crossProduct P Q ψ₀) /
        ((𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) - ⨅ ψ : Equiv.Perm S, crossProduct P Q ψ) =
      corrected (crossProduct P Q ψ₀) (⨅ ψ : Equiv.Perm S, crossProduct P Q ψ)
        (𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) ∧
    ((𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) - crossProduct P Q ψ₀) /
        ((𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) -
          ⨅ ψ : Equiv.Perm S, crossProduct P Q ψ) ≤ 1 := by
  have hb : BddBelow (Set.range fun ψ : Equiv.Perm S => crossProduct P Q ψ) :=
    (Set.finite_range _).bddBelow
  have h : ⨅ ψ : Equiv.Perm S, crossProduct P Q ψ ≤ (𝔼 ψ : Equiv.Perm S, crossProduct P Q ψ) :=
    le_expect univ_nonempty fun ψ _ => ciInf_le hb ψ
  constructor
  · rw [corrected, ← neg_sub, ← neg_sub (⨅ ψ : Equiv.Perm S, crossProduct P Q ψ), neg_div_neg_eq]
  · exact div_le_one_of_le₀ (by linarith [ciInf_le hb ψ₀]) (by linarith)

/-! ### The index of Eq. (12) -/

omit [DecidableEq S] in
theorem sum_relativeWeight (u : S → ι) (hu : ∀ i, 2 ≤ classSize u i) :
    ∑ i, ∑ i', (classSize u i : ℝ) * classSize u i' * relativeWeight u i i' -
        ∑ i, classSize u i * relativeWeight u i i =
      Fintype.card ι * √((Fintype.card S : ℝ) * (Fintype.card S - 1)) := by
  rw [← sum_sub_distrib]
  have h : ∀ i, ∑ i', (classSize u i : ℝ) * classSize u i' * relativeWeight u i i' -
      classSize u i * relativeWeight u i i = √((Fintype.card S : ℝ) * (Fintype.card S - 1)) :=
    fun i => by
      have h1 : (2 : ℝ) ≤ classSize u i := by exact_mod_cast hu i
      have h2 : (classSize u i : ℝ) - 1 ≠ 0 := by linarith
      rw [sum_eq_single i (fun i' _ h => by rw [relativeWeight_ne u h.symm, mul_zero])
        (fun h => absurd (mem_univ i) h), relativeWeight_self]
      field_simp
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

/-- **Section 3.1** (`eq12-mean`): the expectation of (12) is `R C`. Every class has at least two
objects: otherwise a term of (12) is a quotient by 0. -/
theorem expect_relativeIndex (u : S → ι) (w : S → κ) (hu : ∀ i, 2 ≤ classSize u i)
    (hw : ∀ j, 2 ≤ classSize w j) :
    𝔼 ψ : Equiv.Perm S, relativeIndex u (w ∘ ψ) = Fintype.card ι * Fintype.card κ := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
  · have : IsEmpty ι := ⟨fun i => by simpa [classSize] using hu i⟩
    simp [relativeIndex]
  simp only [← equation12]
  rw [expect_crossProduct, sum_relativeWeight u hu, sum_relativeWeight w hw]
  have h0 : classSize u (u x) ≤ Fintype.card S := card_le_univ _
  have h1 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast (hu (u x)).trans h0
  have h2 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  have h4 := Real.mul_self_sqrt (natCast_mul_sub_one_nonneg (Fintype.card S))
  rw [show ∀ a b s c : ℝ, 1 / c * (a * s) * (b * s) = a * b * (s * s) / c from
    fun a b s c => by ring, h4]
  field_simp

/-- **Section 3.1** (`eq12-adjusted`), the adjusted measure: (12) corrected for chance as an
analogue of (5) is `((12) - R C) / (B - R C)`, for every bound `B` on (12). The bound of the paper,
`(1/2) (∑ n (n - 1) / (n_{i.} (n_{i.} - 1)) + ∑ n (n - 1) / (n_{.j} (n_{.j} - 1)))`, is that of
`relativeIndex_le`. -/
theorem corrected_relativeIndex (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S)
    (hu : ∀ i, 2 ≤ classSize u i) (hw : ∀ j, 2 ≤ classSize w j) (B : ℝ) :
    corrected (relativeIndex u (w ∘ ψ₀)) B (𝔼 ψ : Equiv.Perm S, relativeIndex u (w ∘ ψ)) =
      (relativeIndex u (w ∘ ψ₀) - Fintype.card ι * Fintype.card κ) /
        (B - Fintype.card ι * Fintype.card κ) := by
  rw [expect_relativeIndex u w hu hw, corrected]

/-! ### Chi-square and `τ_b` -/

omit [DecidableEq S] in
theorem sum_reciprocalWeight (u : S → ι) (hu : Function.Surjective u) :
    ∑ i, ∑ i', (classSize u i : ℝ) * classSize u i' * reciprocalWeight u i i' -
        ∑ i, classSize u i * reciprocalWeight u i i = Fintype.card S - Fintype.card ι := by
  have h : ∀ i, ∑ i', (classSize u i : ℝ) * classSize u i' * reciprocalWeight u i i' =
      classSize u i := fun i => by
    have h1 := classSize_ne_zero hu i
    rw [sum_eq_single i (fun i' _ h => by rw [reciprocalWeight_ne u h.symm, mul_zero])
      (fun h => absurd (mem_univ i) h), reciprocalWeight_self]
    field_simp
  have h2 : ∀ i, (classSize u i : ℝ) * reciprocalWeight u i i = 1 := fun i => by
    rw [reciprocalWeight_self, mul_one_div_cancel (classSize_ne_zero hu i)]
  simp only [h, h2, sum_classSize_cast, sum_const, card_univ, nsmul_eq_mul, mul_one]

omit [DecidableEq S] in
theorem sum_reciprocalWeightNe (w : S → κ) (hw : Function.Surjective w) :
    ∑ j, ∑ j', (classSize w j : ℝ) * classSize w j' * reciprocalWeightNe w j j' -
        ∑ j, classSize w j * reciprocalWeightNe w j j =
      Fintype.card S * (Fintype.card κ - 1) := by
  have h : ∀ j, ∑ j', (classSize w j : ℝ) * classSize w j' * reciprocalWeightNe w j j' =
      Fintype.card S - classSize w j := fun j => by
    have h1 := classSize_ne_zero hw j
    rw [sum_eq_add_sum_ne j, reciprocalWeightNe_self, mul_zero, zero_add,
      sum_congr rfl fun j' hj' => by
        rw [reciprocalWeightNe_ne w (mem_filter.mp hj').2.symm,
          show (classSize w j : ℝ) * classSize w j' * (1 / classSize w j) = classSize w j' by
            field_simp], eq_sub_iff_add_eq',
      ← sum_eq_add_sum_ne j fun j' => (classSize w j' : ℝ), sum_classSize_cast]
  simp only [h, reciprocalWeightNe_self, mul_zero, sum_const_zero, sub_zero, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, sum_classSize_cast]
  ring

omit [DecidableEq S] in
theorem sum_different (w : S → κ) :
    ∑ j, ∑ j', (classSize w j : ℝ) * classSize w j' * different j j' -
        ∑ j, classSize w j * different j j =
      (Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize w j : ℝ) ^ 2 := by
  have h0 : ∀ j : κ, different j j = 0 := fun j => ite_eq_left rfl
  have h : ∀ j, ∑ j', (classSize w j : ℝ) * classSize w j' * different j j' =
      classSize w j * (Fintype.card S - classSize w j) := fun j => by
    rw [sum_eq_add_sum_ne j, h0, mul_zero, zero_add, sum_congr rfl fun j' hj' => by
      rw [show different j j' = 1 from ite_eq_right (mem_filter.mp hj').2.symm, mul_one], ← mul_sum]
    congr 1
    rw [eq_sub_iff_add_eq', ← sum_eq_add_sum_ne j fun j' => (classSize w j' : ℝ),
      sum_classSize_cast]
  simp only [h, h0, mul_zero, sum_const_zero, sub_zero, mul_sub, sum_sub_distrib, ← sum_mul,
    sum_classSize_cast, sq]

/-- **Section 3.3** (`sec3.3-eq14`): the specification in (14) leads to the expectation
`(n - R) (C - 1) / (n - 1)`. The classes are not empty. -/
theorem expect_equation14 (u : S → ι) (w : S → κ) (hu : Function.Surjective u)
    (hw : Function.Surjective w) :
    𝔼 ψ : Equiv.Perm S,
        crossProduct (proximity u (reciprocalWeight u)) (proximity w (reciprocalWeightNe w)) ψ =
      ((Fintype.card S : ℝ) - Fintype.card ι) * (Fintype.card κ - 1) / (Fintype.card S - 1) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have : IsEmpty ι := ⟨fun i => hS.elim (hu i).choose⟩
    simp [crossProduct]
  have hn : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [expect_crossProduct, sum_reciprocalWeight u hu, sum_reciprocalWeightNe w hw,
    show ∀ n a c m : ℝ, 1 / (n * m) * a * (n * c) = n * (a * c) / (n * m) from
      fun n a c m => by ring, mul_div_mul_left _ _ hn]

/-- **Section 3.3** (`sec3.3-eq16`): the alternative in (16) leads to the expectation
`(n - R) (n² - ∑ n_{.j}²) / (n (n - 1))`. The classes of `U` are not empty. -/
theorem expect_equation16 (u : S → ι) (w : S → κ) (hu : Function.Surjective u) :
    𝔼 ψ : Equiv.Perm S,
        crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ =
      ((Fintype.card S : ℝ) - Fintype.card ι) *
        ((Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize w j : ℝ) ^ 2) /
          ((Fintype.card S : ℝ) * (Fintype.card S - 1)) := by
  rw [expect_crossProduct, sum_reciprocalWeight u hu, sum_different]
  ring

/-- **Section 3.3** (`sec3.3-linear`): the expectation of the chi-square statistic is
`n (R - 1) (C - 1) / (n - 1)`. -/
theorem expect_chiSquare (u : S → ι) (w : S → κ)
    (hu : Function.Surjective u) (hw : Function.Surjective w) :
    𝔼 ψ : Equiv.Perm S, chiSquare u (w ∘ ψ) =
      Fintype.card S * ((Fintype.card ι : ℝ) - 1) * (Fintype.card κ - 1) /
        (Fintype.card S - 1) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have : IsEmpty ι := ⟨fun i => hS.elim (hu i).choose⟩
    simp [chiSquare]
  by_cases h2 : (Fintype.card S : ℝ) - 1 = 0
  · have h1 : Fintype.card S = 1 := by exact_mod_cast sub_eq_zero.mp h2
    have h3 : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have h4 : Fintype.card κ = 1 := le_antisymm (h1 ▸ Fintype.card_le_of_surjective w hw)
      (Fintype.card_pos_iff.mpr (hS.map w))
    have h5 : ∀ ψ, crossProduct (proximity u (reciprocalWeight u))
        (proximity w (reciprocalWeightNe w)) ψ = 0 := fun ψ =>
      sum_eq_zero fun r _ => sum_eq_zero fun s _ => by
        rw [proximity, ite_eq_left (Subsingleton.elim r s), zero_mul]
    simp [equation15 u w _ hw, h2, h4, h5]
  simp only [equation15 u w _ hw, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  rw [expect_equation14 u w hu hw]
  field_simp
  ring

/-- **Section 3.3** (`sec3.3-linear`): the expectation of `τ_b` is `(R - 1) / (n - 1)`. -/
theorem expect_tauB (u : S → ι) (w : S → κ) (hu : Function.Surjective u) (hw : ∃ x y, w x ≠ w y) :
    𝔼 ψ : Equiv.Perm S, tauB u (w ∘ ψ) = ((Fintype.card ι : ℝ) - 1) / (Fintype.card S - 1) := by
  have h := ((sq_sub_sum_sq_pos_iff w).mpr hw).ne'
  have hn : 2 ≤ Fintype.card S := by
    obtain ⟨x, y, hxy⟩ := hw
    exact Fintype.one_lt_card_iff.mpr ⟨x, y, fun h => hxy (h ▸ rfl)⟩
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have h2 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  simp only [equation17 u w _ hw, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  rw [expect_equation16 u w hu]
  field_simp
  ring

omit [Fintype ι] [Fintype κ] in
/-- **Section 3.3** (`sec3.3-linear`): 0 is a lower bound on `Γ(ψ)`, and so on its minimum, for
weights that are not negative, such as those of (14) and (16). -/
theorem crossProduct_nonneg (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    0 ≤ crossProduct (proximity u (reciprocalWeight u)) (proximity w (reciprocalWeightNe w)) ψ ∧
      0 ≤ crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ := by
  have h : ∀ {α : Type _} [DecidableEq α] (x : S → α) (p : α → α → ℝ), (∀ i i', 0 ≤ p i i') →
      ∀ r s, 0 ≤ proximity x p r s := fun x p hp r s => by
    rw [proximity]; split_ifs
    exacts [le_rfl, hp _ _]
  have h' : ∀ (p : κ → κ → ℝ), (∀ j j', 0 ≤ p j j') → ∀ r s, 0 ≤ proximity w p r s :=
    fun p hp r s => by
      rw [proximity]; split_ifs
      exacts [le_rfl, hp _ _]
  have h1 : ∀ i i', 0 ≤ reciprocalWeight u i i' := fun i i' => by
    rw [reciprocalWeight]; split_ifs <;> positivity
  have h2 : ∀ j j', 0 ≤ reciprocalWeightNe w j j' := fun j j' => by
    rw [reciprocalWeightNe]; split_ifs <;> positivity
  have h3 : ∀ j j' : κ, 0 ≤ different j j' := fun j j' => by
    rw [different]; split_ifs <;> positivity
  exact ⟨sum_nonneg fun r _ => sum_nonneg fun s _ => mul_nonneg (h u _ h1 _ _) (h' _ h2 _ _),
    sum_nonneg fun r _ => sum_nonneg fun s _ => mul_nonneg (h u _ h1 _ _) (h' _ h3 _ _)⟩

/-- **Section 3.3** (`sec3.3-linear`): with the bound 0 on the minimum, the normalized index of (14)
is `(χ² - E(χ²)) / (n (C - 1) - E(χ²))`, a linear transformation of the chi-square statistic. -/
theorem normalized_equation14 (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S)
    (hw : Function.Surjective w) :
    ((𝔼 ψ : Equiv.Perm S, crossProduct (proximity u (reciprocalWeight u))
          (proximity w (reciprocalWeightNe w)) ψ) -
        crossProduct (proximity u (reciprocalWeight u)) (proximity w (reciprocalWeightNe w)) ψ₀) /
      ((𝔼 ψ : Equiv.Perm S, crossProduct (proximity u (reciprocalWeight u))
          (proximity w (reciprocalWeightNe w)) ψ) - 0) =
      corrected (chiSquare u (w ∘ ψ₀)) (Fintype.card S * (Fintype.card κ - 1))
        (𝔼 ψ : Equiv.Perm S, chiSquare u (w ∘ ψ)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [crossProduct, corrected, chiSquare, cell]
  have hn : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [equation15 u w _ hw, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have h := corrected_linear (neg_ne_zero.mpr hn) (Fintype.card S * ((Fintype.card κ : ℝ) - 1))
    (crossProduct (proximity u (reciprocalWeight u)) (proximity w (reciprocalWeightNe w)) ψ₀) 0
    (𝔼 ψ : Equiv.Perm S, crossProduct (proximity u (reciprocalWeight u))
      (proximity w (reciprocalWeightNe w)) ψ)
  rw [mul_zero, zero_add] at h
  rw [h, corrected, ← neg_sub, ← neg_sub (0 : ℝ), neg_div_neg_eq]

/-- **Section 3.3** (`sec3.3-linear`): with the bound 0 on the minimum, the normalized index of (16)
is `(τ_b - E(τ_b)) / (1 - E(τ_b))`, a linear transformation of `τ_b`. -/
theorem normalized_equation16 (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S)
    (hw : ∃ x y, w x ≠ w y) :
    ((𝔼 ψ : Equiv.Perm S,
        crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ) -
        crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ₀) /
      ((𝔼 ψ : Equiv.Perm S, crossProduct (proximity u (reciprocalWeight u))
          (proximity w different) ψ) - 0) =
      corrected (tauB u (w ∘ ψ₀)) 1 (𝔼 ψ : Equiv.Perm S, tauB u (w ∘ ψ)) := by
  have h0 := ((sq_sub_sum_sq_pos_iff w).mpr hw).ne'
  have hn : (Fintype.card S : ℝ) ≠ 0 := by
    obtain ⟨x, _⟩ := hw
    have : Nonempty S := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  simp only [equation17 u w _ hw, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have h := corrected_linear (div_ne_zero (neg_ne_zero.mpr hn) h0) 1
    (crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ₀) 0
    (𝔼 ψ : Equiv.Perm S, crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ)
  rw [mul_zero, zero_add] at h
  rw [h, corrected, ← neg_sub, ← neg_sub (0 : ℝ), neg_div_neg_eq]

end Hubert1985
