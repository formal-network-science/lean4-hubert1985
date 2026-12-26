module

public import Hubert1985.MatrixComparison.CrossProduct
public import Hubert1985.RandIndex.MoreyAgresti

/-! # Section 3.1: weighted cells, chi-square and `τ_b`

Two choices of weights in the cross-product index: the pairs of type (i), each cell relative to the
number of pairs expected in it (Eq. (12)), and the pairs of type (iv), which give linear
transformations of the chi-square statistic (Eqs. (14) and (15)) and of the Goodman-Kruskal
statistic `τ_b` (Eqs. (16) and (17)). -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ### Cells relative to their expected number of pairs -/

/-- The weights of Section 3.1 for (12): `√(n (n - 1)) / (n_{i.} (n_{i.} - 1))` within the class
`i`, and 0 between two classes. -/
noncomputable def relativeWeight (u : S → ι) (i i' : ι) : ℝ :=
  if i = i' then √((Fintype.card S : ℝ) * (Fintype.card S - 1)) /
    ((classSize u i : ℝ) * (classSize u i - 1)) else 0

/-- Eq. (12), the sum over the cells of the number of ordered object pairs, each relative to its
expected number. -/
noncomputable def relativeIndex (u : S → ι) (v : S → κ) : ℝ :=
  ∑ i, ∑ j, (cell u v i j : ℝ) * (cell u v i j - 1) /
    ((classSize u i : ℝ) * (classSize u i - 1) * (classSize v j * (classSize v j - 1)) /
      ((Fintype.card S : ℝ) * (Fintype.card S - 1)))

/-- **Section 3.1** (`cell-ordered`): the expected number of ordered object pairs in the cell formed
by the row `i` and the column `j` is `n_{i.} (n_{i.} - 1) n_{.j} (n_{.j} - 1) / (n (n - 1))`. -/
theorem cell_ordered_mean (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    nullMean u v (fun u' v' => (cell u' v' i j : ℝ) * (cell u' v' i j - 1)) =
      (classSize u i : ℝ) * (classSize u i - 1) * (classSize v j * (classSize v j - 1)) /
        ((Fintype.card S : ℝ) * (Fintype.card S - 1)) := by
  rw [nullMean_congr u v (g := fun u' v' => 2 * ((cell u' v' i j).choose 2 : ℝ) + 0)
    fun u' v' _ _ => by rw [Nat.cast_choose_two]; ring, nullMean_linear, equation2_cell,
    Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
  have h : ∀ a b N : ℝ, 2 * (a / 2 * (b / 2) / (N / 2)) + 0 = a * b / N := fun a b N => by ring
  exact h _ _ _

omit [DecidableEq S] in
theorem natCast_mul_sub_one_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * (m - 1) := by
  rcases m.eq_zero_or_pos with rfl | h
  · simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (by linarith)

omit [DecidableEq S] [Fintype ι] in
theorem relativeWeight_ne (u : S → ι) {i i' : ι} (h : i ≠ i') : relativeWeight u i i' = 0 :=
  ite_eq_right h

omit [DecidableEq S] [Fintype ι] in
theorem relativeWeight_self (u : S → ι) (i : ι) :
    relativeWeight u i i = √((Fintype.card S : ℝ) * (Fintype.card S - 1)) /
      ((classSize u i : ℝ) * (classSize u i - 1)) := ite_eq_left rfl

/-- **Eq. (12)** (`eq12`): the index (12) is obtained from (11) with the weights
`√(n (n - 1)) / (n_{i.} (n_{i.} - 1))` and `√(n (n - 1)) / (n_{.j} (n_{.j} - 1))`. -/
theorem equation12 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u (relativeWeight u)) (proximity w (relativeWeight w)) ψ =
      relativeIndex u (w ∘ ψ) := by
  rw [equation11 u w _ _ ψ (fun i i' h => relativeWeight_ne u h)
    fun j j' h => relativeWeight_ne w h,
    relativeIndex, classSize_comp]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [relativeWeight_self, relativeWeight_self, mul_assoc, div_mul_div_comm,
    Real.mul_self_sqrt (natCast_mul_sub_one_nonneg _), div_div_eq_mul_div]
  ring

/-- The ordered pairs of elements of the parts of a set are among those of the set. -/
theorem sum_mul_sub_one_le {α : Type*} [Fintype α] (c : α → ℕ) {m : ℕ} (hm : ∑ k, c k = m) :
    ∑ k, (c k : ℝ) * (c k - 1) ≤ (m : ℝ) * (m - 1) := by
  have h1 : ∀ k, (c k : ℝ) * (c k - 1) ≤ c k * (m - 1) := fun k => by
    have : (c k : ℝ) ≤ m := by
      exact_mod_cast hm ▸ single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ k)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (sum_le_sum fun k _ => h1 k).trans_eq ?_
  rw [← sum_mul, ← hm]; push_cast; rfl

omit [DecidableEq S] in
/-- **Section 3.1** (`eq12-bound`): an upper bound on (12), `(1/2) (∑ n (n - 1) / (n_{i.} (n_{i.} -
1)) + ∑ n (n - 1) / (n_{.j} (n_{.j} - 1)))`. The paper's quotients need two objects in every class;
a class with one object has the quotient 0 here, on both sides. The paper gives no argument; the
proof bounds each cell by `2 x y ≤ x² + y²` and sums over the rows and the columns. -/
theorem relativeIndex_le (u : S → ι) (v : S → κ) :
    relativeIndex u v ≤ 1 / 2 *
      (∑ i, (Fintype.card S : ℝ) * (Fintype.card S - 1) / (classSize u i * (classSize u i - 1)) +
        ∑ j, (Fintype.card S : ℝ) * (Fintype.card S - 1) /
          (classSize v j * (classSize v j - 1))) := by
  set N : ℝ := (Fintype.card S : ℝ) * (Fintype.card S - 1)
  set a : ι → ℝ := fun i => (classSize u i : ℝ) * (classSize u i - 1) with ha
  set b : κ → ℝ := fun j => (classSize v j : ℝ) * (classSize v j - 1) with hb
  set x : ι → κ → ℝ := fun i j => (cell u v i j : ℝ) * (cell u v i j - 1) with hx
  have hN : 0 ≤ N := natCast_mul_sub_one_nonneg _
  have ha0 : ∀ i, 0 ≤ a i := fun i => natCast_mul_sub_one_nonneg _
  have hb0 : ∀ j, 0 ≤ b j := fun j => natCast_mul_sub_one_nonneg _
  have hx0 : ∀ i j, 0 ≤ x i j := fun i j => natCast_mul_sub_one_nonneg _
  have hrow : ∀ i, ∑ j, x i j ≤ a i := fun i => sum_mul_sub_one_le _ (table1_row u v i)
  have hcol : ∀ j, ∑ i, x i j ≤ b j := fun j => sum_mul_sub_one_le _ (table1_column u v j)
  have hterm : ∀ i j, x i j / (a i * b j / N) ≤
      1 / 2 * N * (x i j * (1 / a i ^ 2) + x i j * (1 / b j ^ 2)) := fun i j => by
    have h := two_mul_le_add_sq (1 / a i) (1 / b j)
    rw [div_pow, div_pow, one_pow] at h
    calc x i j / (a i * b j / N) = 1 / 2 * N * x i j * (2 * (1 / a i) * (1 / b j)) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv]; ring
      _ ≤ 1 / 2 * N * x i j * (1 / a i ^ 2 + 1 / b j ^ 2) :=
          mul_le_mul_of_nonneg_left h (by have := hx0 i j; positivity)
      _ = _ := by ring
  have hq : ∀ c y : ℝ, y ≤ c → 0 ≤ c → y * (1 / c ^ 2) ≤ 1 / c := fun c y h h0 => by
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) h1]; nlinarith
  calc relativeIndex u v ≤ ∑ i, ∑ j,
        1 / 2 * N * (x i j * (1 / a i ^ 2) + x i j * (1 / b j ^ 2)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ = 1 / 2 * N * (∑ i, (∑ j, x i j) * (1 / a i ^ 2) + ∑ j, (∑ i, x i j) * (1 / b j ^ 2)) := by
        simp only [← mul_sum, sum_add_distrib, sum_mul]
        rw [sum_comm (f := fun i j => x i j * (1 / b j ^ 2))]
    _ ≤ 1 / 2 * N * (∑ i, 1 / a i + ∑ j, 1 / b j) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (sum_le_sum fun i _ => hq _ _ (hrow i) (ha0 i))
          (sum_le_sum fun j _ => hq _ _ (hcol j) (hb0 j))) (by positivity)
    _ = _ := by
        rw [mul_assoc, mul_add, mul_sum, mul_sum]
        simp only [mul_one_div]
        rfl

/-! ### Chi-square -/

/-- The weights of (14) and (16) for the matrix `P`: `1 / n_{i.}` within the class `i`, and 0
between two classes. -/
noncomputable def reciprocalWeight (u : S → ι) (i i' : ι) : ℝ :=
  if i = i' then 1 / (classSize u i : ℝ) else 0

/-- The weights of (14) for the matrix `Q`: `1 / n_{.j}` for the class `j` and another class, and 0
within a class. -/
noncomputable def reciprocalWeightNe (v : S → κ) (j j' : κ) : ℝ :=
  if j = j' then 0 else 1 / (classSize v j : ℝ)

/-- The weights of (16) for the matrix `Q`: 1 between two classes and 0 within a class. -/
def different (j j' : κ) : ℝ := if j = j' then 0 else 1

omit [DecidableEq S] [Fintype ι] in
theorem reciprocalWeight_ne (u : S → ι) {i i' : ι} (h : i ≠ i') : reciprocalWeight u i i' = 0 :=
  ite_eq_right h

omit [DecidableEq S] [Fintype ι] in
theorem reciprocalWeight_self (u : S → ι) (i : ι) :
    reciprocalWeight u i i = 1 / (classSize u i : ℝ) := ite_eq_left rfl

omit [DecidableEq S] [Fintype κ] in
theorem reciprocalWeightNe_self (v : S → κ) (j : κ) : reciprocalWeightNe v j j = 0 :=
  ite_eq_left rfl

omit [DecidableEq S] [Fintype κ] in
theorem reciprocalWeightNe_ne (v : S → κ) {j j' : κ} (h : j ≠ j') :
    reciprocalWeightNe v j j' = 1 / (classSize v j : ℝ) := ite_eq_right h

omit [DecidableEq S] [Fintype ι] in
theorem sum_cell_ne (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    ∑ j' with j' ≠ j, (cell u v i j' : ℝ) = classSize u i - cell u v i j := by
  rw [eq_sub_iff_add_eq', ← sum_eq_add_sum_ne j fun j' => (cell u v i j' : ℝ)]
  exact_mod_cast table1_row u v i

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
theorem cell_mul_classSize_div (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    (cell u v i j : ℝ) * classSize u i / classSize u i = cell u v i j := by
  rcases eq_or_ne (classSize u i) 0 with h | h
  · have h1 : cell u v i j ≤ classSize u i := card_le_card fun x hx => by
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    rw [h] at h1
    simp [Nat.le_zero.mp h1]
  · exact mul_div_cancel_right₀ _ (by exact_mod_cast h)

omit [DecidableEq S] [Fintype ι] in
/-- The ordered pairs of type (iv) with the first object in the cell `(i, j)`, over `n_{i.}`. -/
theorem sum_cell_mul_cell_ne (u : S → ι) (v : S → κ) (i : ι) (j : κ) (c : ℝ) :
    ∑ j' with j' ≠ j, (cell u v i j : ℝ) * cell u v i j' * (1 / classSize u i) * c =
      (cell u v i j - (cell u v i j : ℝ) ^ 2 / classSize u i) * c := by
  have h : ∀ j', (cell u v i j : ℝ) * cell u v i j' * (1 / classSize u i) * c =
      cell u v i j / classSize u i * c * cell u v i j' := fun j' => by ring
  simp only [h, ← mul_sum, sum_cell_ne]
  have h2 := cell_mul_classSize_div u v i j
  calc (cell u v i j : ℝ) / classSize u i * c * (classSize u i - cell u v i j) =
        (cell u v i j * classSize u i / classSize u i -
          (cell u v i j : ℝ) ^ 2 / classSize u i) * c := by
        ring
    _ = _ := by rw [h2]

omit [DecidableEq S] [Fintype κ] in
theorem classSize_ne_zero {v : S → κ} (hv : Function.Surjective v) (j : κ) :
    (classSize v j : ℝ) ≠ 0 := by
  obtain ⟨x, hx⟩ := hv j
  exact_mod_cast (card_pos.mpr ⟨x, by simpa using hx⟩).ne'

/-- **Eq. (14)** (`eq14`): with `p̄_{ii} = 1 / n_{i.}` and `q̄_{jj'} = 1 / n_{.j}` when `j ≠ j'`,
the index (13) reduces to `C - ∑ n_{ij}² / (n_{i.} n_{.j})`. The `C` classes of `V` are not empty.
-/
theorem equation14 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hw : Function.Surjective w) :
    crossProduct (proximity u (reciprocalWeight u)) (proximity w (reciprocalWeightNe w)) ψ =
      Fintype.card κ -
        ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) ^ 2 / (classSize u i * classSize w j) := by
  rw [equation13 u w _ _ ψ (fun i i' h => reciprocalWeight_ne u h) (reciprocalWeightNe_self w)]
  have h1 : ∀ i j, ∑ j' with j' ≠ j, (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i j' *
      reciprocalWeight u i i * reciprocalWeightNe w j j' =
      cell u (w ∘ ψ) i j / classSize w j -
        (cell u (w ∘ ψ) i j : ℝ) ^ 2 / (classSize u i * classSize w j) := fun i j => by
    rw [sum_congr rfl fun j' hj' => by
      rw [reciprocalWeight_self, reciprocalWeightNe_ne w (mem_filter.mp hj').2.symm],
      sum_cell_mul_cell_ne, sub_mul, mul_one_div, div_mul_div_comm, mul_one]
  simp only [h1, sum_sub_distrib]
  congr 1
  rw [sum_comm]
  have h2 : ∀ j, (∑ i, (cell u (w ∘ ψ) i j : ℝ)) / classSize w j = 1 := fun j => by
    rw [div_eq_one_iff_eq (classSize_ne_zero hw j), ← classSize_comp w ψ]
    exact_mod_cast table1_column u (w ∘ ψ) j
  simp only [← sum_div, h2, sum_const, card_univ, nsmul_eq_mul, mul_one]

omit [DecidableEq S] in
/-- **Section 3.1** (`eq15`), the chi-square statistic: `χ² = n (∑ n_{ij}² / (n_{i.} n_{.j}) - 1)`.
-/
theorem chiSquare_eq (u : S → ι) (v : S → κ) :
    chiSquare u v = Fintype.card S *
      (∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 / (classSize u i * classSize v j) - 1) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [chiSquare]
  have hn : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ i j, ((cell u v i j : ℝ) - classSize u i * classSize v j / Fintype.card S) ^ 2 /
      (classSize u i * classSize v j / Fintype.card S) =
      Fintype.card S * ((cell u v i j : ℝ) ^ 2 / (classSize u i * classSize v j)) -
        2 * cell u v i j + classSize u i * classSize v j / Fintype.card S := fun i j => by
    by_cases h0 : (classSize u i : ℝ) * classSize v j = 0
    · have hc : (cell u v i j : ℝ) = 0 := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · have := cell_mul_classSize_div u v i j
          rw [h1, mul_zero, zero_div] at this
          exact this.symm
        · have := cell_mul_classSize_div v u j i
          rw [h1, mul_zero, zero_div, ← cell_comm] at this
          exact this.symm
      simp [h0, hc]
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h0
      field_simp
      ring
  simp only [chiSquare, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
  have h2 := sum_cell_cast u v
  have h3 : ∑ i, (classSize u i : ℝ) * ∑ j, (classSize v j : ℝ) =
      (Fintype.card S : ℝ) * Fintype.card S := by
    rw [← sum_mul, sum_classSize_cast, sum_classSize_cast]
  rw [h2, h3, mul_div_cancel_right₀ _ hn]
  ring

/-- **Eq. (15)** (`eq15`): `χ² = -n Γ(ψ₀) + n (C - 1)`, for the index of (14). -/
theorem equation15 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hw : Function.Surjective w) :
    chiSquare u (w ∘ ψ) = -(Fintype.card S : ℝ) *
        crossProduct (proximity u (reciprocalWeight u)) (proximity w (reciprocalWeightNe w)) ψ +
      Fintype.card S * (Fintype.card κ - 1) := by
  rw [equation14 u w ψ hw, chiSquare_eq, classSize_comp]
  ring

omit [DecidableEq S] in
theorem chiSquare_comm (u : S → ι) (v : S → κ) : chiSquare u v = chiSquare v u := by
  rw [chiSquare, chiSquare, sum_comm]
  simp only [cell_comm u v, mul_comm (classSize u _ : ℝ)]

omit [DecidableEq S] in
theorem chiSquare_inv (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    chiSquare w (u ∘ (ψ⁻¹ : Equiv.Perm S)) = chiSquare u (w ∘ ψ) := by
  rw [chiSquare, chiSquare, sum_comm, classSize_comp, classSize_comp]
  simp only [cell_inv, mul_comm (classSize w _ : ℝ)]

/-- **Eq. (15)** (`eq15`), starting with the pairs of type (iii): a similar equivalence results with
`R` in place of `C`, for the weights `p̄_{ii'} = 1 / n_{i.}` when `i ≠ i'` and
`q̄_{jj} = 1 / n_{.j}`. -/
theorem equation15_typeIII (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hu : Function.Surjective u) :
    chiSquare u (w ∘ ψ) = -(Fintype.card S : ℝ) *
        crossProduct (proximity u (reciprocalWeightNe u)) (proximity w (reciprocalWeight w)) ψ +
      Fintype.card S * (Fintype.card ι - 1) := by
  rw [crossProduct_comm, ← equation15 w u ψ⁻¹ hu, chiSquare_inv]

/-! ### The Goodman-Kruskal statistic -/

/-- **Eq. (16)** (`eq16`): with `p̄_{ii} = 1 / n_{i.}` and `q̄_{jj'} = 1` when `j ≠ j'`, the index
(13) is `n - ∑ n_{ij}² / n_{i.}`. -/
theorem equation16 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ =
      Fintype.card S - ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) ^ 2 / classSize u i := by
  rw [equation13 u w _ _ ψ (fun i i' h => reciprocalWeight_ne u h) fun j => ite_eq_left rfl]
  have h1 : ∀ i j, ∑ j' with j' ≠ j, (cell u (w ∘ ψ) i j : ℝ) * cell u (w ∘ ψ) i j' *
      reciprocalWeight u i i * different j j' =
      cell u (w ∘ ψ) i j - (cell u (w ∘ ψ) i j : ℝ) ^ 2 / classSize u i := fun i j => by
    rw [sum_congr rfl fun j' hj' => by
      rw [reciprocalWeight_self, show different j j' = 1 from
        ite_eq_right (mem_filter.mp hj').2.symm], sum_cell_mul_cell_ne, mul_one]
  simp only [h1, sum_sub_distrib]
  rw [sum_cell_cast]

/-- **Eq. (17)** (`eq17`): `τ_b = (-n / (n² - ∑ n_{.j}²)) Γ(ψ₀) + 1`, for the index of (16). The
partition `V` has at least two classes: otherwise `τ_b` is a quotient by 0. -/
theorem equation17 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) (hw : ∃ x y, w x ≠ w y) :
    tauB u (w ∘ ψ) = -(Fintype.card S : ℝ) /
        ((Fintype.card S : ℝ) ^ 2 - ∑ j, (classSize w j : ℝ) ^ 2) *
          crossProduct (proximity u (reciprocalWeight u)) (proximity w different) ψ + 1 := by
  have h := ((sq_sub_sum_sq_pos_iff w).mpr hw).ne'
  rw [equation16, tauB, classSize_comp]
  field_simp
  ring

end Hubert1985
