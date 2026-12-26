module

public import Hubert1985.MatrixComparison.Normalization
public import Hubert1985.MatrixComparison.Regression

/-! # Section 4: concordant and discordant object triples

Concordant and discordant triples of the 0-1 matrices of Table 4, their numbers, and the difference
`Con - Dis` from the cells of the contingency table (Eqs. (18) to (21)). -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Hubert1985

/-! ### Sums over the ordered triples of distinct objects -/

section Sums

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A sum over the triples of distinct objects, object by object. -/
theorem sum_triples (F : S → S → S → ℝ) :
    ∑ t ∈ triples S, F t.1 t.2.1 t.2.2 =
      ∑ r, (∑ s ∈ univ.erase r, ∑ t ∈ univ.erase r, F r s t - ∑ s ∈ univ.erase r, F r s s) := by
  rw [triples, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ r)]
  rw [sum_eq_zero (s := univ) (f := fun t => if (r, r, t).1 ≠ (r, r, t).2.1 ∧ _ then _ else _)
    fun t _ => ite_eq_right fun h => h.1 rfl, zero_add]
  refine sum_congr rfl fun s hs => ?_
  have hs' : r ≠ s := (ne_of_mem_erase hs).symm
  rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_erase.mpr ⟨hs'.symm, mem_univ s⟩)]
  congr 1
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
  exact ⟨fun h => ⟨h.2.2.symm, h.2.1.symm⟩, fun h => ⟨hs', h.2.symm, h.1.symm⟩⟩

theorem card_erase_cast (r : S) : (#(univ.erase r) : ℝ) = Fintype.card S - 1 := by
  rw [card_erase_of_mem (mem_univ r), card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]

/-- **Section 4** (`sec4-triples`): there are `n (n - 1) (n - 2)` ordered triples of distinct
objects. -/
theorem card_triples :
    (#(triples S) : ℝ) = Fintype.card S * (Fintype.card S - 1) * (Fintype.card S - 2) := by
  have h := sum_triples (S := S) fun _ _ _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_cast, card_univ] at h
  rw [h]; ring

/-- The sum over the triples of the products of the differences of two functions. -/
theorem sum_triples_sub_mul_sub (f g : S → S → ℝ) :
    ∑ t ∈ triples S, (f t.1 t.2.1 - f t.1 t.2.2) * (g t.1 t.2.1 - g t.1 t.2.2) =
      2 * ∑ r, ((Fintype.card S - 1) * ∑ s ∈ univ.erase r, f r s * g r s -
        (∑ s ∈ univ.erase r, f r s) * ∑ s ∈ univ.erase r, g r s) := by
  rw [sum_triples fun r s t => (f r s - f r t) * (g r s - g r t), mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h : ∀ s t, (f r s - f r t) * (g r s - g r t) =
      f r s * g r s - f r s * g r t - g r s * f r t + f r t * g r t := fun s t => by ring
  simp only [sub_self, mul_zero, sum_const_zero, sub_zero, h, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_erase_cast]
  simp only [← mul_sum, ← sum_mul]
  ring

/-- The sum over the triples of a product of functions of the pairs `(r, s)` and `(r, t)`. -/
theorem sum_triples_mul (f g : S → S → ℝ) (h : ∀ r s, f r s * g r s = 0) :
    ∑ t ∈ triples S, f t.1 t.2.1 * g t.1 t.2.2 =
      ∑ r, (∑ s ∈ univ.erase r, f r s) * ∑ s ∈ univ.erase r, g r s := by
  rw [sum_triples fun r s t => f r s * g r t]
  refine sum_congr rfl fun r _ => ?_
  simp only [h, sum_const_zero, sub_zero, sum_mul_sum]

theorem sum_triples_swap (F : S → S → S → ℝ) :
    ∑ t ∈ triples S, F t.1 t.2.2 t.2.1 = ∑ t ∈ triples S, F t.1 t.2.1 t.2.2 := by
  rw [sum_triples fun r s t => F r t s, sum_triples F]
  exact sum_congr rfl fun r _ => by rw [sum_comm]

end Sums

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [DecidableEq ι] [DecidableEq κ]

/-! ### Concordance and discordance -/

omit [Fintype S] [DecidableEq S] in
theorem order_eq (P : S → S → ℝ) (t : S × S × S) :
    order P t = 1 ∨ order P t = 0 ∨ order P t = -1 := by
  rcases lt_trichotomy (P t.1 t.2.1 - P t.1 t.2.2) 0 with h | h | h
  · exact Or.inr (Or.inr (Real.sign_of_neg h))
  · exact Or.inr (Or.inl (by rw [order, h, Real.sign_zero]))
  · exact Or.inl (Real.sign_of_pos h)

/-- **Eq. (18)** (`eq18`): `Con - Dis = ∑ sign(p_{rs} - p_{rt}) sign(q_{ψ(r)ψ(s)} - q_{ψ(r)ψ(t)})`,
over the triples of distinct objects. -/
theorem equation18 (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    (con P Q ψ : ℝ) - dis P Q ψ = ∑ t ∈ triples S, Real.sign (P t.1 t.2.1 - P t.1 t.2.2) *
      Real.sign (Q (ψ t.1) (ψ t.2.1) - Q (ψ t.1) (ψ t.2.2)) := by
  rw [con, dis, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  change _ = order P t * order Q (mapTriple ψ t)
  rcases order_eq P t with h | h | h <;> rcases order_eq Q (mapTriple ψ t) with h' | h' | h' <;>
    rw [h, h'] <;> norm_num

/-- **Section 4.1** (`sec4.1-lambda`): `Con - Dis` is the cross-product measure `Λ(ψ)` of the
three-argument functions `p̃` and `q̃`, the sum being over the triples of distinct objects. -/
theorem con_sub_dis (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    (con P Q ψ : ℝ) - dis P Q ψ = tripleProduct P Q ψ := equation18 P Q ψ

theorem mem_triples {t : S × S × S} :
    t ∈ triples S ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  rw [triples, mem_filter, and_iff_right (mem_univ t)]

omit [Fintype S] [DecidableEq S] in
theorem sign_same_sub_same (u : S → ι) (r s t : S) :
    Real.sign (same (u r) (u s) - same (u r) (u t)) = same (u r) (u s) - same (u r) (u t) := by
  simp only [same]
  split_ifs <;> simp [Real.sign_neg, Real.sign_one]

omit [Fintype S] in
/-- The order information of the 0-1 matrix of a partition. -/
theorem order_proximity (u : S → ι) {t : S × S × S} (h1 : t.1 ≠ t.2.1) (h2 : t.1 ≠ t.2.2) :
    order (proximity u same) t = same (u t.1) (u t.2.1) - same (u t.1) (u t.2.2) := by
  rw [order, proximity, proximity, ite_eq_right h1, ite_eq_right h2, sign_same_sub_same]

theorem order_proximity_mapTriple (w : S → κ) (ψ : Equiv.Perm S) {t : S × S × S}
    (ht : t ∈ triples S) :
    order (proximity w same) (mapTriple ψ t) =
      same ((w ∘ ψ) t.1) ((w ∘ ψ) t.2.1) - same ((w ∘ ψ) t.1) ((w ∘ ψ) t.2.2) := by
  obtain ⟨h1, h2, -⟩ := mem_triples.mp ht
  exact order_proximity w (ψ.injective.ne h1) (ψ.injective.ne h2)

/-- **Section 4** (`sec4-types`): a triple is concordant when `(r, s)` is a pair of type (i) and
`(r, t)` one of type (ii), or conversely. -/
theorem concordant_iff (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) {t : S × S × S}
    (ht : t ∈ triples S) :
    order (proximity u same) t * order (proximity w same) (mapTriple ψ t) = 1 ↔
      ((u t.1 = u t.2.1 ∧ (w ∘ ψ) t.1 = (w ∘ ψ) t.2.1) ∧
          (u t.1 ≠ u t.2.2 ∧ (w ∘ ψ) t.1 ≠ (w ∘ ψ) t.2.2)) ∨
        ((u t.1 ≠ u t.2.1 ∧ (w ∘ ψ) t.1 ≠ (w ∘ ψ) t.2.1) ∧
          (u t.1 = u t.2.2 ∧ (w ∘ ψ) t.1 = (w ∘ ψ) t.2.2)) := by
  rw [order_proximity_mapTriple w ψ ht,
    order_proximity u (mem_triples.mp ht).1 (mem_triples.mp ht).2.1]
  simp only [same]
  split_ifs <;> simp_all <;> norm_num

/-- **Section 4** (`sec4-types`): a triple is discordant when `(r, s)` is a pair of type (iv) and
`(r, t)` one of type (iii), or conversely. -/
theorem discordant_iff (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) {t : S × S × S}
    (ht : t ∈ triples S) :
    order (proximity u same) t * order (proximity w same) (mapTriple ψ t) = -1 ↔
      ((u t.1 = u t.2.1 ∧ (w ∘ ψ) t.1 ≠ (w ∘ ψ) t.2.1) ∧
          (u t.1 ≠ u t.2.2 ∧ (w ∘ ψ) t.1 = (w ∘ ψ) t.2.2)) ∨
        ((u t.1 ≠ u t.2.1 ∧ (w ∘ ψ) t.1 = (w ∘ ψ) t.2.1) ∧
          (u t.1 = u t.2.2 ∧ (w ∘ ψ) t.1 ≠ (w ∘ ψ) t.2.2)) := by
  rw [order_proximity_mapTriple w ψ ht,
    order_proximity u (mem_triples.mp ht).1 (mem_triples.mp ht).2.1]
  simp only [same]
  split_ifs <;> simp_all <;> norm_num

omit [Fintype S] [DecidableEq S] in
/-- **Section 4** (`sec4-types`): a triple is neither concordant nor discordant when `p_{rs}` and
`p_{rt}` are tied, or `q_{ψ(r)ψ(s)}` and `q_{ψ(r)ψ(t)}` are, or both. -/
theorem tied_iff (P Q : S → S → ℝ) (ψ : Equiv.Perm S) (t : S × S × S) :
    (order P t * order Q (mapTriple ψ t) ≠ 1 ∧ order P t * order Q (mapTriple ψ t) ≠ -1) ↔
      P t.1 t.2.1 = P t.1 t.2.2 ∨ Q (ψ t.1) (ψ t.2.1) = Q (ψ t.1) (ψ t.2.2) := by
  have h0 : ∀ (M : S → S → ℝ) (t : S × S × S), order M t = 0 ↔ M t.1 t.2.1 = M t.1 t.2.2 :=
    fun M t => by rw [order, Real.sign_eq_zero_iff, sub_eq_zero]
  rw [← h0 P t, show Q (ψ t.1) (ψ t.2.1) = Q (ψ t.1) (ψ t.2.2) ↔ _ from (h0 Q (mapTriple ψ t)).symm]
  rcases order_eq P t with h | h | h <;> rcases order_eq Q (mapTriple ψ t) with h' | h' | h' <;>
    rw [h, h'] <;> norm_num

variable [Fintype ι] [Fintype κ]

/-- **Section 4** (`sec4-matches`): Rand's index is based on the number of exact matches between `P`
and `Q`: twice the number `A` of agreements is the number of off-diagonal positions `(r, s)` with
`p_{rs} = q_{ψ₀(r)ψ₀(s)}`. The matches of ones alone are counted by (9)
(`crossProduct_same_eq_card`). -/
theorem two_mul_agreements (u : S → ι) (w : S → κ) (ψ₀ : Equiv.Perm S) :
    2 * (agreements u (w ∘ ψ₀) : ℝ) = #{x ∈ (univ : Finset S).offDiag |
      proximity u same x.1 x.2 = proximity w same (ψ₀ x.1) (ψ₀ x.2)} := by
  have h : ∀ x : S × S, (if proximity u same x.1 x.2 = proximity w same (ψ₀ x.1) (ψ₀ x.2)
      then (1 : ℝ) else 0) = 1 - proximity u same x.1 x.2 - proximity w same (ψ₀ x.1) (ψ₀ x.2) +
        2 * (proximity u same x.1 x.2 * proximity w same (ψ₀ x.1) (ψ₀ x.2)) := fun x => by
    simp only [proximity, same]
    split_ifs <;> simp_all; norm_num
  have hu := sum_offDiag_same u 1
  simp only [Equiv.Perm.coe_one, id_eq] at hu
  rw [← sum_boole]
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [card_offDiag, hu, sum_offDiag_same, sum_offDiag_mul, equation1_choose,
    within_eq_of_classSize_eq (classSize_comp w ψ₀)]
  ring

/-- **Section 4** (`sec4-fisher`): for two 0-1 sequences `x` and `y` on the objects, with `a` and
`b` ones, the number of objects coded by a one in both is the statistic of Fisher's exact test: it
is an entry of their 2 × 2 table, and for randomly matched sequences it has the hypergeometric
distribution, `C(a, k) C(n - a, b - k) / C(n, b)`. -/
theorem fisher_exact (x y : S → Fin 2) {k : ℕ} (hk : k ≤ classSize y 1) :
    (𝔼 ψ : Equiv.Perm S, if cell x (y ∘ ψ) 1 1 = k then (1 : ℝ) else 0) =
      ((classSize x 1).choose k : ℝ) *
        (Fintype.card S - classSize x 1).choose (classSize y 1 - k) /
          (Fintype.card S).choose (classSize y 1) := by
  have hx : classSize x 0 + classSize x 1 = Fintype.card S := by
    simpa [Fin.sum_univ_two] using sum_classSize x
  have hy : classSize y 0 + classSize y 1 = Fintype.card S := by
    simpa [Fin.sum_univ_two] using sum_classSize y
  have hr : ∀ (ψ : Equiv.Perm S) i, cell x (y ∘ ψ) i 0 + cell x (y ∘ ψ) i 1 = classSize x i :=
    fun ψ i => by simpa [Fin.sum_univ_two] using table1_row x (y ∘ ψ) i
  have hc : ∀ (ψ : Equiv.Perm S) j, cell x (y ∘ ψ) 0 j + cell x (y ∘ ψ) 1 j = classSize y j :=
    fun ψ j => by simpa [Fin.sum_univ_two, classSize_comp] using table1_column x (y ∘ ψ) j
  by_cases h : k ≤ classSize x 1 ∧ classSize y 1 - k ≤ classSize x 0
  · obtain ⟨h1, h2⟩ := h
    have ht : ∀ ψ : Equiv.Perm S, cell x (y ∘ ψ) 1 1 = k ↔ cell x (y ∘ ψ) =
        ![![classSize x 0 - (classSize y 1 - k), classSize y 1 - k], ![classSize x 1 - k, k]] :=
      fun ψ => by
        have e1 := hr ψ 0
        have e2 := hr ψ 1
        have e3 := hc ψ 1
        constructor
        · intro h
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> omega
        · intro h
          rw [h]; rfl
    simp only [ht]
    rw [table_law x y _ (by
        intro i; fin_cases i <;> simp [Fin.sum_univ_two] <;> omega) (by
        intro j; fin_cases j <;> simp [Fin.sum_univ_two] <;> omega)]
    rw [show Fintype.card S - classSize x 1 = classSize x 0 by omega,
      Nat.cast_choose ℝ h1, Nat.cast_choose ℝ h2,
      Nat.cast_choose ℝ (show classSize y 1 ≤ Fintype.card S by omega),
      show Fintype.card S - classSize y 1 = classSize y 0 by omega]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  · rw [expect_eq_zero fun ψ _ => ite_eq_right fun h' => h ⟨by have := hr ψ 1; omega, by
      have := hr ψ 0; have := hc ψ 1; omega⟩]
    rcases not_and_or.mp h with h | h
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]; simp
    · rw [Nat.choose_eq_zero_of_lt (n := Fintype.card S - classSize x 1) (by omega)]; simp

/-! ### The numbers of concordant and discordant triples -/

section Cells

omit [Fintype ι] [Fintype κ] in
theorem sum_erase_same (u : S → ι) (r : S) :
    ∑ s ∈ univ.erase r, same (u r) (u s) = classSize u (u r) - 1 := by
  rw [eq_sub_iff_add_eq, show (1 : ℝ) = same (u r) (u r) from (ite_eq_left rfl).symm,
    sum_erase_add _ _ (mem_univ r)]
  simp only [same, sum_boole, classSize, eq_comm]

omit [Fintype ι] [Fintype κ] in
theorem sum_erase_same_mul (u : S → ι) (v : S → κ) (r : S) :
    ∑ s ∈ univ.erase r, same (u r) (u s) * same (v r) (v s) = cell u v (u r) (v r) - 1 := by
  have h : ∀ s, same (u r) (u s) * same (v r) (v s) = same (u r, v r) (u s, v s) := fun s => by
    simp only [same, Prod.mk.injEq, ite_and]
    split_ifs <;> simp
  simp only [h]
  rw [sum_erase_same (fun x => (u x, v x)) r, cell_eq_classSize]

omit [Fintype ι] [Fintype κ] in
/-- The order information of a triple, for the two 0-1 matrices, in terms of the classes. -/
theorem order_mul_order (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) {t : S × S × S}
    (ht : t ∈ triples S) :
    order (proximity u same) t * order (proximity w same) (mapTriple ψ t) =
      (same (u t.1) (u t.2.1) - same (u t.1) (u t.2.2)) *
        (same ((w ∘ ψ) t.1) ((w ∘ ψ) t.2.1) - same ((w ∘ ψ) t.1) ((w ∘ ψ) t.2.2)) := by
  rw [order_proximity_mapTriple w ψ ht,
    order_proximity u (mem_triples.mp ht).1 (mem_triples.mp ht).2.1]

/-- **Eq. (19)** (`eq19`): from the cell frequencies of the contingency table, `Con - Dis = 2 ((n -
1) ∑ n_{ij} (n_{ij} - 1) - ∑ (n_{i.} - 1) (n_{.j} - 1) n_{ij})`. -/
theorem equation19 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ =
      2 * (((Fintype.card S : ℝ) - 1) *
          ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) -
        ∑ i, ∑ j, ((classSize u i : ℝ) - 1) * (classSize w j - 1) * cell u (w ∘ ψ) i j) := by
  have h18 := equation18 (proximity u same) (proximity w same) ψ
  rw [h18]
  change ∑ t ∈ triples S, order (proximity u same) t * order (proximity w same) (mapTriple ψ t) = _
  rw [sum_congr rfl fun t ht => order_mul_order u w ψ ht,
    sum_triples_sub_mul_sub (fun r s => same (u r) (u s)) fun r s => same ((w ∘ ψ) r) ((w ∘ ψ) s)]
  simp only [sum_erase_same, sum_erase_same_mul]
  rw [sum_sub_distrib, ← mul_sum,
    sum_apply_apply_eq u (w ∘ ψ) fun i j => (cell u (w ∘ ψ) i j : ℝ) - 1,
    sum_apply_apply_eq u (w ∘ ψ) fun i j =>
      ((classSize u i : ℝ) - 1) * (classSize (w ∘ ψ) j - 1), classSize_comp]
  simp only [mul_comm (cell u (w ∘ ψ) _ _ : ℝ) (((classSize u _ : ℝ) - 1) * _)]

omit [Fintype ι] [Fintype κ] in
theorem same_zero_or_one (i i' : ι) : same i i' = 0 ∨ same i i' = 1 := by
  rw [same]; split_ifs <;> simp

/-- **Eq. (19)** (`eq19`): the number of concordant triples from the cells:
`Con = 2 ∑ n_{ij} (n_{ij} - 1) (n - n_{i.} - n_{.j} + n_{ij})`. -/
theorem con_eq (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) =
      2 * ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) *
        (Fintype.card S - classSize u i - classSize w j + cell u (w ∘ ψ) i j) := by
  set a : S → S → ℝ := fun r s => same (u r) (u s) with ha
  set b : S → S → ℝ := fun r s => same ((w ∘ ψ) r) ((w ∘ ψ) s) with hb
  have h01 : ∀ r s, (a r s = 0 ∨ a r s = 1) ∧ (b r s = 0 ∨ b r s = 1) := fun r s =>
    ⟨same_zero_or_one _ _, same_zero_or_one _ _⟩
  rw [con, ← sum_boole]
  have h : ∀ t ∈ triples S, (if order (proximity u same) t *
      order (proximity w same) (mapTriple ψ t) = 1 then (1 : ℝ) else 0) =
      a t.1 t.2.1 * b t.1 t.2.1 * ((1 - a t.1 t.2.2) * (1 - b t.1 t.2.2)) +
        a t.1 t.2.2 * b t.1 t.2.2 * ((1 - a t.1 t.2.1) * (1 - b t.1 t.2.1)) := fun t ht => by
    rw [order_mul_order u w ψ ht]
    change (if (a t.1 t.2.1 - a t.1 t.2.2) * (b t.1 t.2.1 - b t.1 t.2.2) = 1
      then (1 : ℝ) else 0) = _
    obtain ⟨h1, h2⟩ := h01 t.1 t.2.1
    obtain ⟨h3, h4⟩ := h01 t.1 t.2.2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num
  have h0 : ∀ r s, a r s * b r s * ((1 - a r s) * (1 - b r s)) = 0 := fun r s => by
    obtain ⟨h1, -⟩ := h01 r s
    rcases h1 with h1 | h1 <;> rw [h1] <;> ring
  rw [sum_congr rfl h, sum_add_distrib,
    sum_triples_swap fun r s t => a r s * b r s * ((1 - a r t) * (1 - b r t)),
    sum_triples_mul (fun r s => a r s * b r s) (fun r s => (1 - a r s) * (1 - b r s)) h0, ← two_mul]
  congr 1
  have h2 : ∀ r, ∑ s ∈ univ.erase r, (1 - a r s) * (1 - b r s) =
      Fintype.card S - classSize u (u r) - classSize w ((w ∘ ψ) r) +
        cell u (w ∘ ψ) (u r) ((w ∘ ψ) r) := fun r => by
    have h3 : ∀ s, (1 - a r s) * (1 - b r s) = 1 - a r s - b r s + a r s * b r s := fun s => by ring
    simp only [h3, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      card_erase_cast]
    simp only [ha, hb, sum_erase_same, sum_erase_same_mul]
    rw [classSize_comp]; ring
  simp only [h2]
  simp only [ha, hb, sum_erase_same_mul]
  rw [sum_apply_apply_eq u (w ∘ ψ) fun i j => ((cell u (w ∘ ψ) i j : ℝ) - 1) *
    (Fintype.card S - classSize u i - classSize w j + cell u (w ∘ ψ) i j)]
  simp only [mul_assoc]

/-- **Eq. (19)** (`eq19`): the number of discordant triples from the cells:
`Dis = 2 ∑ n_{ij} (n_{i.} - n_{ij}) (n_{.j} - n_{ij})`. -/
theorem dis_eq (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (dis (proximity u same) (proximity w same) ψ : ℝ) =
      2 * ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (classSize u i - cell u (w ∘ ψ) i j) *
        (classSize w j - cell u (w ∘ ψ) i j) := by
  set a : S → S → ℝ := fun r s => same (u r) (u s) with ha
  set b : S → S → ℝ := fun r s => same ((w ∘ ψ) r) ((w ∘ ψ) s) with hb
  have h01 : ∀ r s, (a r s = 0 ∨ a r s = 1) ∧ (b r s = 0 ∨ b r s = 1) := fun r s =>
    ⟨same_zero_or_one _ _, same_zero_or_one _ _⟩
  rw [dis, ← sum_boole]
  have h : ∀ t ∈ triples S, (if order (proximity u same) t *
      order (proximity w same) (mapTriple ψ t) = -1 then (1 : ℝ) else 0) =
      a t.1 t.2.1 * (1 - b t.1 t.2.1) * ((1 - a t.1 t.2.2) * b t.1 t.2.2) +
        a t.1 t.2.2 * (1 - b t.1 t.2.2) * ((1 - a t.1 t.2.1) * b t.1 t.2.1) := fun t ht => by
    rw [order_mul_order u w ψ ht]
    change (if (a t.1 t.2.1 - a t.1 t.2.2) * (b t.1 t.2.1 - b t.1 t.2.2) = -1
      then (1 : ℝ) else 0) = _
    obtain ⟨h1, h2⟩ := h01 t.1 t.2.1
    obtain ⟨h3, h4⟩ := h01 t.1 t.2.2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num
  have h0 : ∀ r s, a r s * (1 - b r s) * ((1 - a r s) * b r s) = 0 := fun r s => by
    obtain ⟨h1, -⟩ := h01 r s
    rcases h1 with h1 | h1 <;> rw [h1] <;> ring
  rw [sum_congr rfl h, sum_add_distrib,
    sum_triples_swap fun r s t => a r s * (1 - b r s) * ((1 - a r t) * b r t),
    sum_triples_mul (fun r s => a r s * (1 - b r s)) (fun r s => (1 - a r s) * b r s) h0, ← two_mul]
  congr 1
  have h2 : ∀ r, (∑ s ∈ univ.erase r, a r s * (1 - b r s)) =
      classSize u (u r) - cell u (w ∘ ψ) (u r) ((w ∘ ψ) r) := fun r => by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    simp only [ha, hb, sum_erase_same, sum_erase_same_mul]
    ring
  have h3 : ∀ r, (∑ s ∈ univ.erase r, (1 - a r s) * b r s) =
      classSize w ((w ∘ ψ) r) - cell u (w ∘ ψ) (u r) ((w ∘ ψ) r) := fun r => by
    simp only [sub_mul, one_mul, sum_sub_distrib]
    simp only [ha, hb, sum_erase_same, sum_erase_same_mul]
    rw [classSize_comp]; ring
  simp only [h2, h3]
  rw [sum_apply_apply_eq u (w ∘ ψ) fun i j => ((classSize u i : ℝ) - cell u (w ∘ ψ) i j) *
    (classSize w j - cell u (w ∘ ψ) i j)]
  simp only [mul_assoc]

/-- **Section 4.1** (`sec4.1-lambda`): the distribution of `Con - Dis` under the null model is that
of `Λ(ψ)` for a random permutation: every function `G` of the index has the same mean. -/
theorem con_sub_dis_law (u : S → ι) (w : S → κ) (G : ℝ → ℝ) :
    nullMean u w (fun u' v' => G (tripleProduct (proximity u' same) (proximity v' same) 1)) =
      𝔼 ψ : Equiv.Perm S, G (tripleProduct (proximity u same) (proximity w same) ψ) := by
  have h := nullMean_eq_expect_perm u w fun c => G (2 * (((Fintype.card S : ℝ) - 1) *
    ∑ i, ∑ j, (c i j : ℝ) * (c i j - 1) -
      ∑ i, ∑ j, ((classSize u i : ℝ) - 1) * (classSize w j - 1) * c i j))
  simp only [← con_sub_dis, equation19]
  rw [← h]
  refine nullMean_congr u w fun u' v' hu hv => ?_
  rw [hu, hv]
  rfl

/-! ### Comparison with the adjusted Rand index -/

/-- **Eq. (20)** (`eq20`): (19) in terms of object pairs, `Con - Dis = 4 (n - 1) ∑ (C(n_{ij}, 2) -
C(n_{i.}, 2) C(n_{.j}, 2) / C(n, 2) · n_{ij} / (n_{i.} n_{.j} / n))`. -/
theorem equation20 (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ =
      4 * ((Fintype.card S : ℝ) - 1) * ∑ i, ∑ j, (((cell u (w ∘ ψ) i j).choose 2 : ℝ) -
        ((classSize u i).choose 2 : ℝ) * (classSize w j).choose 2 / (Fintype.card S).choose 2 *
          (cell u (w ∘ ψ) i j / ((classSize u i : ℝ) * classSize w j / Fintype.card S))) := by
  by_cases hn : 2 ≤ Fintype.card S
  swap
  · have h0 : triples S = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      exact hn (Fintype.one_lt_card_iff.mpr ⟨t.1, t.2.1, (mem_triples.mp ht).1⟩)
    have h1 : ∀ i j, (cell u (w ∘ ψ) i j).choose 2 = 0 := fun i j =>
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (card_le_univ _) (by omega))
    have h2 : ∀ i, (classSize u i).choose 2 = 0 := fun i =>
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (card_le_univ _) (by omega))
    simp [con, dis, h0, h1, h2]
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have h1 : (Fintype.card S : ℝ) ≠ 0 := by positivity
  have h2 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  rw [equation19, mul_sub, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
  by_cases h0 : (classSize u i : ℝ) * classSize w j = 0
  · have hc : (cell u (w ∘ ψ) i j : ℝ) = 0 := by
      rcases mul_eq_zero.mp h0 with h3 | h3
      · have := cell_mul_classSize_div u (w ∘ ψ) i j
        rw [h3, mul_zero, zero_div] at this
        exact this.symm
      · have := cell_mul_classSize_div (w ∘ ψ) u j i
        rw [classSize_comp, h3, mul_zero, zero_div, ← cell_comm] at this
        exact this.symm
    simp [hc]
  · obtain ⟨h3, h4⟩ := mul_ne_zero_iff.mp h0
    field_simp
    ring

omit [DecidableEq S] in
/-- **Eq. (21)** (`eq21`): the numerator of the adjusted Rand index in (5) is
`∑ (C(n_{ij}, 2) - C(n_{i.}, 2) C(n_{.j}, 2) / C(n, 2))`. -/
theorem equation21 (u : S → ι) (v : S → κ) :
    withinBoth u v - within u * within v / numPairs S =
      ∑ i, ∑ j, (((cell u v i j).choose 2 : ℝ) -
        ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2) := by
  simp only [sum_sub_distrib, ← sum_div, ← sum_mul_sum]
  rfl

end Cells

/-! ### The contribution of a cell -/

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
theorem expected_cell_pos {u : S → ι} {v : S → κ} {i : ι} {j : κ} (hi : classSize u i ≠ 0)
    (hj : classSize v j ≠ 0) : 0 < (classSize u i : ℝ) * classSize v j / Fintype.card S := by
  have hn : 0 < Fintype.card S := (Nat.pos_of_ne_zero hi).trans_le (card_le_univ _)
  have := Nat.pos_of_ne_zero hi
  have := Nat.pos_of_ne_zero hj
  positivity

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
/-- **Section 4** (`sec4-cells`): the multiplicative term `n_{ij} / (n_{i.} n_{.j} / n)` of (20) is
greater than 1, or less than 1, as the observed cell frequency is greater, or less, than its
expectation `n_{i.} n_{.j} / n`. -/
theorem factor_iff (u : S → ι) (v : S → κ) (i : ι) (j : κ) (hi : classSize u i ≠ 0)
    (hj : classSize v j ≠ 0) :
    (1 < (cell u v i j : ℝ) / ((classSize u i : ℝ) * classSize v j / Fintype.card S) ↔
        (classSize u i : ℝ) * classSize v j / Fintype.card S < cell u v i j) ∧
      ((cell u v i j : ℝ) / ((classSize u i : ℝ) * classSize v j / Fintype.card S) < 1 ↔
        (cell u v i j : ℝ) < (classSize u i : ℝ) * classSize v j / Fintype.card S) :=
  ⟨one_lt_div (expected_cell_pos hi hj), div_lt_one (expected_cell_pos hi hj)⟩

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
/-- **Section 4** (`sec4-cells`): compared to (21), the contribution of the number of object pairs
`C(n_{ij}, 2)` of a cell, in relation to the expectation `C(n_{i.}, 2) C(n_{.j}, 2) / C(n, 2)`, is
reduced in (20) when `n_{ij} > n_{i.} n_{.j} / n` and increased when `n_{ij} < n_{i.} n_{.j} / n`.
The two classes have at least two objects: otherwise the expectation is 0, and the contributions are
equal. -/
theorem contribution_iff (u : S → ι) (v : S → κ) (i : ι) (j : κ) (hi : 2 ≤ classSize u i)
    (hj : 2 ≤ classSize v j) :
    (((cell u v i j).choose 2 : ℝ) -
          ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2 *
            (cell u v i j / ((classSize u i : ℝ) * classSize v j / Fintype.card S)) <
        ((cell u v i j).choose 2 : ℝ) -
          ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2 ↔
        (classSize u i : ℝ) * classSize v j / Fintype.card S < cell u v i j) ∧
      (((cell u v i j).choose 2 : ℝ) -
          ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2 <
        ((cell u v i j).choose 2 : ℝ) -
          ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 / (Fintype.card S).choose 2 *
            (cell u v i j / ((classSize u i : ℝ) * classSize v j / Fintype.card S)) ↔
        (cell u v i j : ℝ) < (classSize u i : ℝ) * classSize v j / Fintype.card S) := by
  have hn : classSize u i ≤ Fintype.card S := card_le_univ _
  have hE : (0 : ℝ) < ((classSize u i).choose 2 : ℝ) * (classSize v j).choose 2 /
      (Fintype.card S).choose 2 := by
    have := Nat.choose_pos hi
    have := Nat.choose_pos hj
    have := Nat.choose_pos (hi.trans hn)
    positivity
  rw [sub_lt_sub_iff_left, sub_lt_sub_iff_left, lt_mul_iff_one_lt_right hE,
    mul_lt_iff_lt_one_right hE]
  exact factor_iff u v i j (by omega) (by omega)

/-- The contribution of the cell `(i, j)` to `Con - Dis` in (19). -/
def tripleContribution (u : S → ι) (v : S → κ) (i : ι) (j : κ) : ℝ :=
  2 * (((Fintype.card S : ℝ) - 1) * ((cell u v i j : ℝ) * (cell u v i j - 1)) -
    ((classSize u i : ℝ) - 1) * (classSize v j - 1) * cell u v i j)

/-- **Section 4** (`sec4-cells`): `Con - Dis` is the sum of the contributions of the cells. -/
theorem con_sub_dis_eq_sum_contribution (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ =
      ∑ i, ∑ j, tripleContribution u (w ∘ ψ) i j := by
  simp only [equation19, tripleContribution, ← mul_sum, sum_sub_distrib, classSize_comp]

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
/-- **Section 4** (`sec4-cells`): each cell that is not empty contributes positively, or negatively,
to `Con - Dis` as `n_{ij} - 1` is greater, or less, than `(n_{i.} - 1) (n_{.j} - 1) / (n - 1)`. -/
theorem tripleContribution_sign (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) (i : ι) (j : κ)
    (h : cell u v i j ≠ 0) :
    (0 < tripleContribution u v i j ↔
        ((classSize u i : ℝ) - 1) * (classSize v j - 1) / (Fintype.card S - 1) < cell u v i j - 1) ∧
      (tripleContribution u v i j < 0 ↔
        (cell u v i j : ℝ) - 1 <
          ((classSize u i : ℝ) - 1) * (classSize v j - 1) / (Fintype.card S - 1)) := by
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have h1 : (0 : ℝ) < Fintype.card S - 1 := by linarith
  have h2 : (0 : ℝ) < cell u v i j := by exact_mod_cast Nat.pos_of_ne_zero h
  have h3 : tripleContribution u v i j = 2 * cell u v i j *
      ((cell u v i j - 1) * (Fintype.card S - 1) - (classSize u i - 1) * (classSize v j - 1)) := by
    rw [tripleContribution]; ring
  have hp : (0 : ℝ) < 2 * cell u v i j := by positivity
  rw [h3, div_lt_iff₀ h1, lt_div_iff₀ h1, mul_pos_iff_of_pos_left hp, sub_pos]
  refine ⟨Iff.rfl, fun h5 => ?_, fun h5 => mul_neg_of_pos_of_neg hp (sub_neg.mpr h5)⟩
  by_contra h6
  exact absurd h5 (not_lt.mpr (mul_nonneg hp.le (sub_nonneg.mpr (not_lt.mp h6))))

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
/-- **Section 4** (`sec4-cells`): what the terms `-1` amount to: the threshold on `n_{ij}` is the
expectation `n_{i.} n_{.j} / n` plus `(n - n_{i.}) (n - n_{.j}) / (n (n - 1))`, which is between 0
and 1. -/
theorem threshold_eq (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) (i : ι) (j : κ) :
    1 + ((classSize u i : ℝ) - 1) * (classSize v j - 1) / (Fintype.card S - 1) =
      (classSize u i : ℝ) * classSize v j / Fintype.card S +
        ((Fintype.card S : ℝ) - classSize u i) * (Fintype.card S - classSize v j) /
          (Fintype.card S * (Fintype.card S - 1)) := by
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have h1 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  field_simp
  ring

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
/-- **Section 4** (`sec4-cells`): each cell that is not empty contributes to `Con - Dis` positively
when `n_{ij}` is at least its expectation plus 1, and negatively when it is less than its
expectation; at the expectation itself, its contribution is not positive. -/
theorem tripleContribution_of_expectation (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) (i : ι)
    (j : κ) (h : cell u v i j ≠ 0) :
    ((classSize u i : ℝ) * classSize v j / Fintype.card S + 1 ≤ cell u v i j →
        0 < tripleContribution u v i j) ∧
      ((cell u v i j : ℝ) < (classSize u i : ℝ) * classSize v j / Fintype.card S →
        tripleContribution u v i j < 0) ∧
      ((cell u v i j : ℝ) = (classSize u i : ℝ) * classSize v j / Fintype.card S →
        tripleContribution u v i j ≤ 0) := by
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have hi : (1 : ℝ) ≤ classSize u i := by
    have h1 : cell u v i j ≤ classSize u i := card_le_card fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
    exact_mod_cast (Nat.pos_of_ne_zero h).trans_le h1
  have hj : (1 : ℝ) ≤ classSize v j := by
    have h1 : cell u v i j ≤ classSize v j := card_le_card fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
    exact_mod_cast (Nat.pos_of_ne_zero h).trans_le h1
  have hi' : (classSize u i : ℝ) ≤ Fintype.card S := by exact_mod_cast card_le_univ _
  have hj' : (classSize v j : ℝ) ≤ Fintype.card S := by exact_mod_cast card_le_univ _
  have hpos : (0 : ℝ) < Fintype.card S * (Fintype.card S - 1) := by nlinarith
  have h0 : 0 ≤ ((Fintype.card S : ℝ) - classSize u i) * (Fintype.card S - classSize v j) /
      (Fintype.card S * (Fintype.card S - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le
  have h1 : ((Fintype.card S : ℝ) - classSize u i) * (Fintype.card S - classSize v j) /
      (Fintype.card S * (Fintype.card S - 1)) < 1 := by
    rw [div_lt_one hpos]
    nlinarith [mul_le_mul (sub_le_sub_left hi (Fintype.card S : ℝ))
      (sub_le_sub_left hj (Fintype.card S : ℝ)) (by linarith) (by linarith)]
  have h2 := threshold_eq hn u v i j
  obtain ⟨h3, h4⟩ := tripleContribution_sign hn u v i j h
  refine ⟨fun h5 => h3.mpr (by linarith), fun h5 => h4.mpr (by linarith), fun h5 => ?_⟩
  by_contra h6
  have := h3.mp (not_le.mp h6)
  linarith

end Hubert1985
