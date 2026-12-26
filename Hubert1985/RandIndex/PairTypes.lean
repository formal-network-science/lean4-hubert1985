module

public import Hubert1985.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import NetworkScience.Partition.Basic

/-! # Section 2: the contingency table and the four types of object pairs

The margins of the contingency table (Table 1), the numbers of object pairs of the four types
(Table 2), and Eq. (1). -/

@[expose] public section

open Finset

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq ι] [DecidableEq κ]

/-- The class sizes are the block sizes of the library `NetworkScience`. -/
theorem classSize_eq_blockSize (u : S → ι) : classSize u = NetworkScience.blockSize u := rfl

/-! ### Sums over the objects and sums over the classes -/

theorem cell_eq_classSize (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    cell u v i j = classSize (fun x => (u x, v x)) (i, j) := by
  simp [cell, classSize, Prod.ext_iff]

theorem cell_comm (u : S → ι) (v : S → κ) (i : ι) (j : κ) : cell u v i j = cell v u j i := by
  simp only [cell, and_comm]

/-- A sum over the objects of a function of the class is a sum over the classes. -/
theorem sum_apply_eq [Fintype ι] (u : S → ι) (f : ι → ℝ) :
    ∑ x, f (u x) = ∑ i, (classSize u i : ℝ) * f i := by
  rw [← sum_fiberwise (g := u) (s := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul, classSize]

variable [Fintype ι] [Fintype κ]

/-- A sum over the objects of a function of the two classes is a sum over the cells. -/
theorem sum_apply_apply_eq (u : S → ι) (v : S → κ) (f : ι → κ → ℝ) :
    ∑ x, f (u x) (v x) = ∑ i, ∑ j, (cell u v i j : ℝ) * f i j := by
  rw [sum_apply_eq (fun x => (u x, v x)) fun p => f p.1 p.2, Fintype.sum_prod_type]
  simp only [cell_eq_classSize]

omit [DecidableEq κ] [Fintype κ] in
/-- The class sizes add up to the number of objects. -/
theorem sum_classSize (u : S → ι) : ∑ i, classSize u i = Fintype.card S :=
  NetworkScience.sum_blockSize u

omit [Fintype ι] in
/-- **Table 1** (`table1`), rows: `∑_j n_{ij} = n_{i.}`, the number of objects in the class `u_i`.
-/
theorem table1_row (u : S → ι) (v : S → κ) (i : ι) : ∑ j, cell u v i j = classSize u i := by
  rw [classSize, card_eq_sum_card_fiberwise (f := v) (t := univ) fun _ _ => mem_univ _]
  exact sum_congr rfl fun j _ => by rw [cell, filter_filter]

omit [Fintype κ] in
/-- **Table 1** (`table1`), columns: `∑_i n_{ij} = n_{.j}`, the number of objects in the class
`v_j`. -/
theorem table1_column (u : S → ι) (v : S → κ) (j : κ) : ∑ i, cell u v i j = classSize v j := by
  simp only [cell_comm u v]
  exact table1_row v u j

/-- **Table 1** (`table1`), the grand total: `n_{..} = n`. -/
theorem table1_total (u : S → ι) (v : S → κ) : ∑ i, ∑ j, cell u v i j = Fintype.card S := by
  simp only [table1_row, sum_classSize]

omit [Fintype S] [DecidableEq ι] [Fintype ι] in
/-- **Table 1** (`table1`): a family of sets `u_1, …, u_R` with union `S` and without common objects
is given by one class function: the paper's partitions are the maps from the objects to the classes.
-/
theorem existsUnique_classes {ι : Type*} (U : ι → Finset S) (hU : ∀ x, ∃ i, x ∈ U i)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (U i) (U i')) :
    ∃! u : S → ι, ∀ i x, x ∈ U i ↔ u x = i := by
  choose u hu using hU
  have key : ∀ i x, x ∈ U i → u x = i := fun i x hx => by
    by_contra h
    exact (disjoint_left.mp (hdisj _ _ h)) (hu x) hx
  refine ⟨u, fun i x => ⟨key i x, fun h => h ▸ hu x⟩, fun w hw => ?_⟩
  funext x
  exact (hw _ x).mp (hu x)

/-! ### The four types of object pairs -/

omit [DecidableEq κ] [Fintype κ] in
/-- The pairs of objects placed in the same class number `∑_i C(n_{i.}, 2)`. -/
theorem card_filter_together (u : S → ι) :
    #{p ∈ pairs S | Together u p} = ∑ i, (classSize u i).choose 2 := by
  classical
  have h : ({p ∈ pairs S | Together u p} : Finset (Finset S)) =
      univ.biUnion fun i => powersetCard 2 {x | u x = i} := by
    ext p
    simp only [pairs, mem_filter, mem_powersetCard, subset_univ, true_and, mem_biUnion, mem_univ]
    constructor
    · rintro ⟨hp, ht⟩
      obtain ⟨x, hx⟩ : p.Nonempty := card_pos.mp (by omega)
      exact ⟨u x, fun y hy => by simpa using ht y hy x hx, hp⟩
    · rintro ⟨i, hi, hp⟩
      refine ⟨hp, fun x hx y hy => ?_⟩
      rw [(mem_filter.mp (hi hx)).2, (mem_filter.mp (hi hy)).2]
  rw [h, card_biUnion]
  · simp only [card_powersetCard, classSize]
  · intro i _ i' _ hii'
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    rw [mem_powersetCard] at hp hp'
    obtain ⟨x, hx⟩ : p.Nonempty := card_pos.mp (by omega)
    exact hii' ((mem_filter.mp (hp.1 hx)).2.symm.trans (mem_filter.mp (hp'.1 hx)).2)

omit [Fintype S] [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem together_prod (u : S → ι) (v : S → κ) (p : Finset S) :
    Together (fun x => (u x, v x)) p ↔ Together u p ∧ Together v p := by
  simp only [Together, Prod.mk.injEq]
  exact ⟨fun h => ⟨fun x hx y hy => (h x hx y hy).1, fun x hx y hy => (h x hx y hy).2⟩,
    fun h x hx y hy => ⟨h.1 x hx y hy, h.2 x hx y hy⟩⟩

theorem typeI_eq (u : S → ι) (v : S → κ) : (typeI u v : ℝ) = withinBoth u v := by
  have h := card_filter_together fun x => (u x, v x)
  simp only [together_prod] at h
  rw [typeI, h, Fintype.sum_prod_type, withinBoth]
  push_cast
  simp only [cell_eq_classSize]

omit [DecidableEq κ] [Fintype κ] in
theorem card_filter_together_cast (u : S → ι) :
    (#{p ∈ pairs S | Together u p} : ℝ) = within u := by
  rw [card_filter_together, within]; push_cast; rfl

omit [Fintype ι] [Fintype κ] in
theorem typeI_add_typeIV (u : S → ι) (v : S → κ) :
    typeI u v + typeIV u v = #{p ∈ pairs S | Together u p} := by
  rw [typeI, typeIV, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

omit [Fintype ι] [Fintype κ] in
theorem typeI_add_typeIII (u : S → ι) (v : S → κ) :
    typeI u v + typeIII u v = #{p ∈ pairs S | Together v p} := by
  have h : ∀ q : Finset S → Prop, ∀ _ : DecidablePred q,
      ({p ∈ pairs S | q p ∧ Together v p} : Finset _) =
        {p ∈ {p ∈ pairs S | Together v p} | q p} := by
    intro q _
    rw [filter_filter]
    simp only [and_comm]
  rw [typeI, typeIII, h, h, card_filter_add_card_filter_not]

omit [Fintype ι] [Fintype κ] in
/-- **Section 2** (`sec2-types`): the four types are exclusive and exhaustive. -/
theorem sum_types (u : S → ι) (v : S → κ) :
    typeI u v + typeII u v + typeIII u v + typeIV u v = (Fintype.card S).choose 2 := by
  have h1 : typeIII u v + typeII u v = #{p ∈ pairs S | ¬ Together u p} := by
    rw [typeII, typeIII, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
  have h2 := typeI_add_typeIV u v
  have h3 : #{p ∈ pairs S | Together u p} + #{p ∈ pairs S | ¬ Together u p} = #(pairs S) :=
    card_filter_add_card_filter_not _
  have h4 : #(pairs S) = (Fintype.card S).choose 2 := by rw [pairs, card_powersetCard, card_univ]
  omega

omit [Fintype ι] [Fintype κ] in
/-- **Section 2** (`sec2-types`): `A + D = C(n, 2)`. -/
theorem agreements_add_disagreements (u : S → ι) (v : S → κ) :
    agreements u v + disagreements u v = (Fintype.card S).choose 2 := by
  have := sum_types u v
  rw [agreements, disagreements]
  omega

omit [Fintype ι] [Fintype κ] in
/-- There are at most `C(n, 2)` agreements. -/
theorem agreements_le_numPairs (u : S → ι) (v : S → κ) : (agreements u v : ℝ) ≤ numPairs S := by
  rw [numPairs, ← agreements_add_disagreements u v]
  exact_mod_cast Nat.le_add_right _ _

theorem typeIV_eq (u : S → ι) (v : S → κ) : (typeIV u v : ℝ) = within u - withinBoth u v := by
  rw [← card_filter_together_cast, ← typeI_add_typeIV u v, ← typeI_eq]
  push_cast; ring

theorem typeIII_eq (u : S → ι) (v : S → κ) : (typeIII u v : ℝ) = within v - withinBoth u v := by
  rw [← card_filter_together_cast, ← typeI_add_typeIII u v, ← typeI_eq]
  push_cast; ring

theorem typeII_eq (u : S → ι) (v : S → κ) :
    (typeII u v : ℝ) = numPairs S + withinBoth u v - (within u + within v) := by
  have h : ((typeI u v + typeII u v + typeIII u v + typeIV u v : ℕ) : ℝ) = numPairs S := by
    rw [sum_types, numPairs]
  push_cast at h
  rw [typeI_eq, typeIII_eq, typeIV_eq] at h
  linarith

/-! ### Binomial coefficients and squares -/

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem numPairs_eq : numPairs S = (Fintype.card S * (Fintype.card S - 1) : ℝ) / 2 := by
  rw [numPairs, Nat.cast_choose_two]

omit [DecidableEq κ] [Fintype κ] in
theorem sum_classSize_cast (u : S → ι) : ∑ i, (classSize u i : ℝ) = Fintype.card S := by
  exact_mod_cast sum_classSize u

theorem sum_cell_cast (u : S → ι) (v : S → κ) :
    ∑ i, ∑ j, (cell u v i j : ℝ) = Fintype.card S := by
  exact_mod_cast table1_total u v

omit [DecidableEq κ] [Fintype κ] in
theorem within_eq (u : S → ι) :
    within u = (∑ i, (classSize u i : ℝ) ^ 2 - Fintype.card S) / 2 := by
  rw [within, ← sum_classSize_cast u, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_choose_two]; ring

theorem withinBoth_eq (u : S → ι) (v : S → κ) :
    withinBoth u v = (∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 - Fintype.card S) / 2 := by
  rw [withinBoth, ← sum_cell_cast u v, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_choose_two]; ring

/-! ### Table 2 -/

/-- **Table 2** (`table2`), type (i): `(1/2) ∑_{i,j} n_{ij} (n_{ij} - 1)` pairs. -/
theorem table2_typeI (u : S → ι) (v : S → κ) :
    (typeI u v : ℝ) = 1 / 2 * ∑ i, ∑ j, (cell u v i j : ℝ) * (cell u v i j - 1) := by
  rw [typeI_eq, withinBoth, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_choose_two]; ring

/-- **Table 2** (`table2`), type (ii): `(1/2) (n² + ∑ n_{ij}² - (∑ n_{i.}² + ∑ n_{.j}²))` pairs. -/
theorem table2_typeII (u : S → ι) (v : S → κ) :
    (typeII u v : ℝ) = 1 / 2 * ((Fintype.card S : ℝ) ^ 2 + ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 -
      (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2)) := by
  rw [typeII_eq, withinBoth_eq, within_eq, within_eq, numPairs_eq]; ring

/-- **Table 2** (`table2`), type (iii): `(1/2) (∑ n_{.j}² - ∑ n_{ij}²)` pairs. -/
theorem table2_typeIII (u : S → ι) (v : S → κ) :
    (typeIII u v : ℝ) =
      1 / 2 * (∑ j, (classSize v j : ℝ) ^ 2 - ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2) := by
  rw [typeIII_eq, withinBoth_eq, within_eq]; ring

/-- **Table 2** (`table2`), type (iv): `(1/2) (∑ n_{i.}² - ∑ n_{ij}²)` pairs. -/
theorem table2_typeIV (u : S → ι) (v : S → κ) :
    (typeIV u v : ℝ) =
      1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 - ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2) := by
  rw [typeIV_eq, withinBoth_eq, within_eq]; ring

/-- **Eq. (1)** (`eq1`), first form, and the row `A` of Table 2:
`A = C(n, 2) + ∑ n_{ij}² - (1/2) (∑ n_{i.}² + ∑ n_{.j}²)`. -/
theorem equation1 (u : S → ι) (v : S → κ) :
    (agreements u v : ℝ) = numPairs S + ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 -
      1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 + ∑ j, (classSize v j : ℝ) ^ 2) := by
  rw [agreements, Nat.cast_add, table2_typeI, table2_typeII, numPairs_eq]
  have h : ∑ i, ∑ j, (cell u v i j : ℝ) * (cell u v i j - 1) =
      ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 - Fintype.card S := by
    rw [← sum_cell_cast u v, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h]; ring

/-- **Eq. (1)** (`eq1`), second form:
`A = C(n, 2) + 2 ∑ C(n_{ij}, 2) - (∑ C(n_{i.}, 2) + ∑ C(n_{.j}, 2))`. -/
theorem equation1_choose (u : S → ι) (v : S → κ) :
    (agreements u v : ℝ) = numPairs S + 2 * withinBoth u v - (within u + within v) := by
  rw [equation1, withinBoth_eq, within_eq, within_eq]; ring

/-- **Table 2** (`table2`), the row `D`: `(1/2) (∑ n_{i.}² + ∑ n_{.j}²) - ∑ n_{ij}²` disagreements.
-/
theorem table2_disagreements (u : S → ι) (v : S → κ) :
    (disagreements u v : ℝ) = 1 / 2 * (∑ i, (classSize u i : ℝ) ^ 2 +
      ∑ j, (classSize v j : ℝ) ^ 2) - ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 := by
  rw [disagreements, Nat.cast_add, table2_typeIII, table2_typeIV]; ring

theorem disagreements_eq (u : S → ι) (v : S → κ) :
    (disagreements u v : ℝ) = within u + within v - 2 * withinBoth u v := by
  rw [disagreements, Nat.cast_add, typeIII_eq, typeIV_eq]; ring

/-- The counts of Table 2, in its order: the types (i) to (iv), `A` and `D`. -/
def table2 (k : Fin 6) (u : S → ι) (v : S → κ) : ℝ :=
  ![(typeI u v : ℝ), typeII u v, typeIII u v, typeIV u v, agreements u v, disagreements u v] k

/-- **Section 2** (`sec2-linear`): when the marginal sums are fixed, each count of Table 2 is a
linear transformation of `∑ n_{ij}²` whose constants depend only on the marginal sums. -/
theorem table2_linear (a : ι → ℕ) (b : κ → ℕ) (k : Fin 6) :
    ∃ c d : ℝ, c ≠ 0 ∧ ∀ (u : S → ι) (v : S → κ), classSize u = a → classSize v = b →
      table2 k u v = c * ∑ i, ∑ j, (cell u v i j : ℝ) ^ 2 + d := by
  set n : ℝ := (Fintype.card S : ℝ)
  set P : ℝ := ∑ i, (a i : ℝ) ^ 2
  set Q : ℝ := ∑ j, (b j : ℝ) ^ 2
  fin_cases k
  · refine ⟨1 / 2, -n / 2, by norm_num, ?_⟩
    rintro u v rfl rfl
    change (typeI u v : ℝ) = _
    rw [typeI_eq, withinBoth_eq]; ring
  · refine ⟨1 / 2, 1 / 2 * (n ^ 2 - (P + Q)), by norm_num, ?_⟩
    rintro u v rfl rfl
    change (typeII u v : ℝ) = _
    rw [table2_typeII]; ring
  · refine ⟨-1 / 2, 1 / 2 * Q, by norm_num, ?_⟩
    rintro u v rfl rfl
    change (typeIII u v : ℝ) = _
    rw [table2_typeIII]; ring
  · refine ⟨-1 / 2, 1 / 2 * P, by norm_num, ?_⟩
    rintro u v rfl rfl
    change (typeIV u v : ℝ) = _
    rw [table2_typeIV]; ring
  · refine ⟨1, numPairs S - 1 / 2 * (P + Q), by norm_num, ?_⟩
    rintro u v rfl rfl
    change (agreements u v : ℝ) = _
    rw [equation1]; ring
  · refine ⟨-1, 1 / 2 * (P + Q), by norm_num, ?_⟩
    rintro u v rfl rfl
    change (disagreements u v : ℝ) = _
    rw [table2_disagreements]; ring

/-- **Section 2** (`sec2-linear`): when the marginal sums are fixed, the counts of Table 2 are
linear transformations of each other. -/
theorem table2_linear_each_other (a : ι → ℕ) (b : κ → ℕ) (k l : Fin 6) :
    ∃ c d : ℝ, c ≠ 0 ∧ ∀ (u : S → ι) (v : S → κ), classSize u = a → classSize v = b →
      table2 k u v = c * table2 l u v + d := by
  obtain ⟨c, d, hc, h⟩ := table2_linear (S := S) a b k
  obtain ⟨c', d', hc', h'⟩ := table2_linear (S := S) a b l
  refine ⟨c / c', d - c / c' * d', div_ne_zero hc hc', fun u v hu hv => ?_⟩
  rw [h u v hu hv, h' u v hu hv]
  field_simp
  ring

/-! ### Bounds on the number of pairs of type (i) -/

theorem withinBoth_nonneg (u : S → ι) (v : S → κ) : 0 ≤ withinBoth u v := by
  rw [← typeI_eq]; positivity

omit [DecidableEq κ] [Fintype κ] in
theorem within_nonneg (u : S → ι) : 0 ≤ within u := by
  rw [← card_filter_together_cast]; positivity

theorem withinBoth_le_left (u : S → ι) (v : S → κ) : withinBoth u v ≤ within u := by
  have := typeIV_eq u v
  have h : (0 : ℝ) ≤ typeIV u v := by positivity
  linarith

theorem withinBoth_le_right (u : S → ι) (v : S → κ) : withinBoth u v ≤ within v := by
  have := typeIII_eq u v
  have h : (0 : ℝ) ≤ typeIII u v := by positivity
  linarith

omit [DecidableEq κ] [Fintype κ] in
theorem within_le_numPairs (u : S → ι) : within u ≤ numPairs S := by
  rw [← card_filter_together_cast, numPairs]
  have h4 : #(pairs S) = (Fintype.card S).choose 2 := by rw [pairs, card_powersetCard, card_univ]
  exact_mod_cast h4 ▸ card_filter_le _ _

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem numPairs_nonneg : 0 ≤ numPairs S := by rw [numPairs]; positivity

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem numPairs_eq_zero (hn : ¬ 2 ≤ Fintype.card S) : numPairs S = 0 := by
  rw [numPairs, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem numPairs_pos (hn : 2 ≤ Fintype.card S) : 0 < numPairs S := by
  rw [numPairs]; exact_mod_cast Nat.choose_pos hn

end Hubert1985
