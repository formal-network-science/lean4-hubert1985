module

public import Hubert1985.Basic.Probability.UniformOn
public import Hubert1985.External.HubertGolledgeCostanzoGale1985.Expectation
public import Hubert1985.ObjectTriples.Counts

/-! # Sections 4.1 and 4.2: the expectation and the normalization of `Con - Dis`

`Con - Dis` is corrected for chance. Four bounds on it give normalized indices with probabilistic
interpretations, and the geometric mean of two of them gives a fifth. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ### Section 4.1 -/

/-- **Section 4.1** (`sec4.1-mean`): the expectation of `Λ(ψ)` is 0, so that `Con - Dis` is already
corrected for chance. -/
theorem expect_con_sub_dis (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) = 0 := by
  simp only [con_sub_dis]
  exact External.HubertGolledgeCostanzoGale1985.expect_tripleProduct P Q

/-- **Section 4.2** (`sec4.2-corrected`), for an index with the expectation 0, the form (4) is the
index divided by the bound that stands for the maximum. -/
theorem corrected_con_sub_dis (P Q : S → S → ℝ) (ψ₀ : Equiv.Perm S) (bound : ℝ) :
    corrected ((con P Q ψ₀ : ℝ) - dis P Q ψ₀) bound
      (𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ)) =
        ((con P Q ψ₀ : ℝ) - dis P Q ψ₀) / bound := by
  rw [expect_con_sub_dis, corrected, sub_zero, sub_zero]

/-! ### The four bounds -/

omit [Fintype S] [DecidableEq S] in
theorem abs_order (P : S → S → ℝ) (t : S × S × S) :
    |order P t| = if order P t ≠ 0 then 1 else 0 := by
  rcases order_eq P t with h | h | h <;> rw [h] <;> norm_num

/-- `∑ |p̃_{rst}|` is the number of the triples that are untied in `P`. -/
theorem sum_abs_order (P : S → S → ℝ) :
    ∑ t ∈ triples S, |order P t| = #{t ∈ triples S | order P t ≠ 0} := by
  simp only [abs_order, sum_boole]

/-- `∑ |q̃_{ψ(r)ψ(s)ψ(t)}| = ∑ |q̃_{rst}|`: a permutation of the rows of `Q` permutes the triples.
-/
theorem sum_abs_order_mapTriple (Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    ∑ t ∈ triples S, |order Q (mapTriple ψ t)| = ∑ t ∈ triples S, |order Q t| := by
  refine sum_equiv (ψ.prodCongr (ψ.prodCongr ψ)) (fun t => ?_) fun t _ => rfl
  simp [mem_triples]

/-- **Section 4.2** (`sec4.2-ii`), the bound (ii): `∑ |p̃_{rst} q̃_{ψ(r)ψ(s)ψ(t)}| = Con + Dis`. -/
theorem bound_ii (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    ∑ t ∈ triples S, |order P t * order Q (mapTriple ψ t)| = (con P Q ψ : ℝ) + dis P Q ψ := by
  rw [con, dis, ← sum_boole, ← sum_boole, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases order_eq P t with h | h | h <;> rcases order_eq Q (mapTriple ψ t) with h' | h' | h' <;>
    rw [h, h'] <;> norm_num

/-- **Section 4.2** (`sec4.2-ii`): the bound (ii) from the cells: `Con + Dis = 2 (∑ n_{ij} (n_{ij} -
1) (n - n_{i.} - n_{.j} + n_{ij}) + ∑ n_{ij} (n_{i.} - n_{ij}) (n_{.j} - n_{ij}))`. -/
theorem con_add_dis (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    (con (proximity u same) (proximity w same) ψ : ℝ) +
        dis (proximity u same) (proximity w same) ψ =
      2 * (∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (cell u (w ∘ ψ) i j - 1) *
          (Fintype.card S - classSize u i - classSize w j + cell u (w ∘ ψ) i j) +
        ∑ i, ∑ j, (cell u (w ∘ ψ) i j : ℝ) * (classSize u i - cell u (w ∘ ψ) i j) *
          (classSize w j - cell u (w ∘ ψ) i j)) := by
  rw [con_eq, dis_eq, mul_add]

omit [Fintype κ] [DecidableEq κ] in
/-- **Section 4.2** (`sec4.2-iii`), the bounds (iii) and (iv):
`∑ |p̃_{rst}| = 2 ∑ n_{i.} (n_{i.} - 1) (n - n_{i.})`, for the 0-1 matrix of a partition. -/
theorem bound_iii (u : S → ι) :
    ∑ t ∈ triples S, |order (proximity u same) t| =
      2 * ∑ i, (classSize u i : ℝ) * (classSize u i - 1) * (Fintype.card S - classSize u i) := by
  have h : ∀ t ∈ triples S, |order (proximity u same) t| =
      (same (u t.1) (u t.2.1) - same (u t.1) (u t.2.2)) *
        (same (u t.1) (u t.2.1) - same (u t.1) (u t.2.2)) := fun t ht => by
    rw [order_proximity u (mem_triples.mp ht).1 (mem_triples.mp ht).2.1]
    simp only [same]
    split_ifs <;> norm_num
  rw [sum_congr rfl h,
    sum_triples_sub_mul_sub (fun r s => same (u r) (u s)) fun r s => same (u r) (u s)]
  have h2 : ∀ i i' : ι, same i i' * same i i' = same i i' := fun i i' => by
    simp only [same]; split_ifs <;> simp
  simp only [h2, sum_erase_same]
  rw [sum_apply_eq u fun i => ((Fintype.card S : ℝ) - 1) * (classSize u i - 1) -
    ((classSize u i : ℝ) - 1) * (classSize u i - 1)]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-! ### Probabilistic interpretations -/

section Probability

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Section 4.2** (`sec4.2-prob`), for the bound (i): `Con / (n (n - 1) (n - 2))` and
`Dis / (n (n - 1) (n - 2))` are the probabilities of a concordant and of a discordant triple, for an
object triple picked at random. -/
theorem probability_i (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    (uniformOn (triples S : Set (S × S × S))).real {t | order P t * order Q (mapTriple ψ t) = 1} =
        con P Q ψ / ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) ∧
      (uniformOn (triples S : Set (S × S × S))).real
        {t | order P t * order Q (mapTriple ψ t) = -1} =
        dis P Q ψ / ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) := by
  classical
  rw [uniformOn_real_setOf, uniformOn_real_setOf, card_triples]
  exact ⟨rfl, rfl⟩

/-- **Section 4.2** (`sec4.2-prob`): for the bound (ii): `Con / (Con + Dis)` and `Dis / (Con + Dis)`
are the probabilities of a concordant and of a discordant triple, conditional on the triple being
either concordant or discordant. -/
theorem probability_ii (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t * order Q (mapTriple ψ t) = 1 ∨
        order P t * order Q (mapTriple ψ t) = -1}]).real
          {t | order P t * order Q (mapTriple ψ t) = 1} =
        con P Q ψ / ((con P Q ψ : ℝ) + dis P Q ψ) ∧
      ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t * order Q (mapTriple ψ t) = 1 ∨
        order P t * order Q (mapTriple ψ t) = -1}]).real
          {t | order P t * order Q (mapTriple ψ t) = -1} =
        dis P Q ψ / ((con P Q ψ : ℝ) + dis P Q ψ) := by
  classical
  have h : (#{t ∈ triples S | order P t * order Q (mapTriple ψ t) = 1 ∨
      order P t * order Q (mapTriple ψ t) = -1} : ℝ) = (con P Q ψ : ℝ) + dis P Q ψ := by
    rw [filter_or, card_union_of_disjoint, Nat.cast_add]
    · rfl
    · exact disjoint_filter.mpr fun t _ h1 h2 => by rw [h1] at h2; norm_num at h2
  rw [cond_uniformOn_real_setOf, cond_uniformOn_real_setOf, h]
  refine ⟨?_, ?_⟩ <;> congr 2 <;> refine congrArg card (filter_congr fun t _ => ?_) <;> tauto

/-- **Section 4.2** (`sec4.2-prob`): for the bound (iii): `Con / ∑ |p̃_{rst}|` and
`Dis / ∑ |p̃_{rst}|` are the probabilities of a concordant and of a discordant triple, conditional
on an untied triple in `U`. -/
theorem probability_iii (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t ≠ 0}]).real
          {t | order P t * order Q (mapTriple ψ t) = 1} =
        con P Q ψ / ∑ t ∈ triples S, |order P t| ∧
      ((uniformOn (triples S : Set (S × S × S)))[|{t | order P t ≠ 0}]).real
          {t | order P t * order Q (mapTriple ψ t) = -1} =
        dis P Q ψ / ∑ t ∈ triples S, |order P t| := by
  classical
  rw [cond_uniformOn_real_setOf, cond_uniformOn_real_setOf, sum_abs_order]
  have h : ∀ c : ℝ, c ≠ 0 → ∀ t, order P t ≠ 0 ∧ order P t * order Q (mapTriple ψ t) = c ↔
      order P t * order Q (mapTriple ψ t) = c := fun c hc t =>
    ⟨And.right, fun h => ⟨fun h0 => hc (by rw [← h, h0, zero_mul]), h⟩⟩
  simp only [h 1 one_ne_zero, h (-1) (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- **Section 4.2** (`sec4.2-prob`): for the bound (iv): `Con / ∑ |q̃_{rst}|` and
`Dis / ∑ |q̃_{rst}|` are the probabilities of a concordant and of a discordant triple, conditional
on an untied triple in `V`. -/
theorem probability_iv (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    ((uniformOn (triples S : Set (S × S × S)))[|{t | order Q (mapTriple ψ t) ≠ 0}]).real
          {t | order P t * order Q (mapTriple ψ t) = 1} =
        con P Q ψ / ∑ t ∈ triples S, |order Q t| ∧
      ((uniformOn (triples S : Set (S × S × S)))[|{t | order Q (mapTriple ψ t) ≠ 0}]).real
          {t | order P t * order Q (mapTriple ψ t) = -1} =
        dis P Q ψ / ∑ t ∈ triples S, |order Q t| := by
  classical
  rw [cond_uniformOn_real_setOf, cond_uniformOn_real_setOf, ← sum_abs_order_mapTriple Q ψ]
  simp only [abs_order, sum_boole]
  have h : ∀ c : ℝ, c ≠ 0 → ∀ t, order Q (mapTriple ψ t) ≠ 0 ∧
      order P t * order Q (mapTriple ψ t) = c ↔ order P t * order Q (mapTriple ψ t) = c :=
    fun c hc t => ⟨And.right, fun h => ⟨fun h0 => hc (by rw [← h, h0, mul_zero]), h⟩⟩
  simp only [h 1 one_ne_zero, h (-1) (by norm_num)]
  exact ⟨rfl, rfl⟩

end Probability

/-! ### The value 1 -/

omit [Fintype ι] [Fintype κ] in
/-- **Section 4.2** (`sec4.2-one`): with the bound (i), the normalized index never attains the value
1, whatever the classes of `U` and `V`: of the triples on three given objects, some are neither
concordant nor discordant. -/
theorem index_i_lt_one (hn : 3 ≤ Fintype.card S) (u : S → ι) (w : S → κ) (ψ : Equiv.Perm S) :
    ((con (proximity u same) (proximity w same) ψ : ℝ) -
        dis (proximity u same) (proximity w same) ψ) /
      ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) < 1 := by
  have hn' : (3 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_lt_one hpos, ← card_triples]
  have h1 : con (proximity u same) (proximity w same) ψ < #(triples S) := by
    refine card_lt_card (filter_ssubset.mpr ?_)
    by_contra hcon
    push Not at hcon
    obtain ⟨r, s, t, hrs, hrt, hst⟩ := Fintype.two_lt_card_iff.mp hn
    have key : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (u a = u b ∧ u a ≠ u c) ∨ (u a ≠ u b ∧ u a = u c) :=
      fun a b c hab hac hbc => by
        have ht : (a, b, c) ∈ triples S := mem_triples.mpr ⟨hab, hac, hbc⟩
        rcases (concordant_iff u w ψ ht).mp (hcon _ ht) with h | h
        · exact Or.inl ⟨h.1.1, h.2.1⟩
        · exact Or.inr ⟨h.1.1, h.2.1⟩
    rcases key r s t hrs hrt hst with ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases key t r s hrt.symm hst.symm hrs with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h' h2.symm
      · exact h' (h.trans h2.symm)
    · rcases key s r t hrs.symm hst hrt with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h h2.symm
      · exact h (h'.trans h2.symm)
  have h2 : (con (proximity u same) (proximity w same) ψ : ℝ) < #(triples S) := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ dis (proximity u same) (proximity w same) ψ := by positivity
  linarith

/-! ### Regression coefficients -/

theorem sum_order (P : S → S → ℝ) : ∑ t ∈ triples S, order P t = 0 := by
  have h := sum_triples_swap fun r s t => order P (r, s, t)
  have h2 : ∀ r s t, order P (r, t, s) = -order P (r, s, t) := fun r s t => by
    rw [order, order, ← Real.sign_neg, neg_sub]
  rw [sum_congr rfl fun t _ => h2 t.1 t.2.1 t.2.2, sum_neg_distrib] at h
  change -∑ t ∈ triples S, order P t = ∑ t ∈ triples S, order P t at h
  linarith

theorem covariation_order (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    LeastSquares.covariation (triples S) (order P) (fun t => order Q (mapTriple ψ t)) =
      #(triples S) * ((con P Q ψ : ℝ) - dis P Q ψ) := by
  rw [LeastSquares.covariation, sum_order, zero_mul, sub_zero, con_sub_dis]
  rfl

omit [Fintype S] [DecidableEq S] in
theorem order_mul_self (P : S → S → ℝ) (t : S × S × S) : order P t * order P t = |order P t| := by
  rcases order_eq P t with h | h | h <;> rw [h] <;> norm_num

theorem covariation_order_self (Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    LeastSquares.covariation (triples S) (fun t => order Q (mapTriple ψ t))
        (fun t => order Q (mapTriple ψ t)) = #(triples S) * ∑ t ∈ triples S, |order Q t| := by
  have h : ∑ t ∈ triples S, order Q (mapTriple ψ t) = 0 := by
    rw [← sum_order Q]
    refine sum_equiv (ψ.prodCongr (ψ.prodCongr ψ)) (fun t => ?_) fun t _ => rfl
    simp [mem_triples]
  rw [LeastSquares.covariation, h, zero_mul, sub_zero, ← sum_abs_order_mapTriple Q ψ]
  simp only [order_mul_self]

/-- **Section 4.2** (`sec4.2-regression`): the index based on (iii) is the regression coefficient in
predicting `q̃_{ψ(r)ψ(s)ψ(t)}` from `p̃_{rst}` over the triples of distinct objects. Some triple is
untied in `P`. -/
theorem regression_iii (P Q : S → S → ℝ) (ψ : Equiv.Perm S)
    (hP : ∑ t ∈ triples S, |order P t| ≠ 0) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (triples S) (order P) (fun t => order Q (mapTriple ψ t)) a b) ↔
      b = ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| := by
  have hT : (#(triples S) : ℝ) ≠ 0 := fun h => hP (by
    rw [Nat.cast_eq_zero, card_eq_zero] at h; rw [h, sum_empty])
  have h1 : LeastSquares.covariation (triples S) (order P) (order P) =
      #(triples S) * ∑ t ∈ triples S, |order P t| := covariation_order_self P 1
  have h2 : ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| =
      LeastSquares.slope (triples S) (order P) fun t => order Q (mapTriple ψ t) := by
    rw [LeastSquares.slope, covariation_order, h1, mul_div_mul_left _ _ hT]
  simp only [IsLeastSquaresLine, LeastSquares.isLeast_iff _ _ _ (h1 ▸ mul_ne_zero hT hP), h2]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- **Section 4.2** (`sec4.2-regression`): the index based on (iv) is the regression coefficient in
predicting `p̃_{rst}` from `q̃_{ψ(r)ψ(s)ψ(t)}`. Some triple is untied in `Q`. -/
theorem regression_iv (P Q : S → S → ℝ) (ψ : Equiv.Perm S)
    (hQ : ∑ t ∈ triples S, |order Q t| ≠ 0) (b : ℝ) :
    (∃ a, IsLeastSquaresLine (triples S) (fun t => order Q (mapTriple ψ t)) (order P) a b) ↔
      b = ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order Q t| := by
  have hT : (#(triples S) : ℝ) ≠ 0 := fun h => hQ (by
    rw [Nat.cast_eq_zero, card_eq_zero] at h; rw [h, sum_empty])
  have h1 := covariation_order_self Q ψ
  have h2 : ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order Q t| =
      LeastSquares.slope (triples S) (fun t => order Q (mapTriple ψ t)) (order P) := by
    rw [LeastSquares.slope, LeastSquares.covariation_comm, covariation_order, h1,
      mul_div_mul_left _ _ hT]
  simp only [IsLeastSquaresLine, LeastSquares.isLeast_iff _ _ _ (h1 ▸ mul_ne_zero hT hQ), h2]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- **Section 4.2** (`sec4.2-geometric`): the geometric mean of the two indices based on (iii) and
(iv) is the absolute value of the index with the bound `√(∑ |p̃_{rst}| ∑ |q̃_{rst}|)`. -/
theorem geometric_mean_iii_iv (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    √(((con P Q ψ : ℝ) - dis P Q ψ) / (∑ t ∈ triples S, |order P t|) *
        (((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order Q t|)) =
      |((con P Q ψ : ℝ) - dis P Q ψ) /
        √((∑ t ∈ triples S, |order P t|) * ∑ t ∈ triples S, |order Q t|)| := by
  rw [div_mul_div_comm, Real.sqrt_div' _ (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)), Real.sqrt_mul_self_eq_abs, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Section 4.2** (`sec4.2-geometric`): the index with the bound `√(∑ |p̃_{rst}| ∑ |q̃_{rst}|)` is
the correlation coefficient of the scores `p̃_{rst}` and `q̃_{ψ(r)ψ(s)ψ(t)}`,
`∑ p̃ q̃ / √(∑ p̃² ∑ q̃²)` (Daniels' generalized correlation coefficient). -/
theorem correlation_eq (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    LeastSquares.correlation (triples S) (order P) (fun t => order Q (mapTriple ψ t)) =
        ((con P Q ψ : ℝ) - dis P Q ψ) /
          √((∑ t ∈ triples S, |order P t|) * ∑ t ∈ triples S, |order Q t|) ∧
      (∑ t ∈ triples S, order P t * order Q (mapTriple ψ t)) /
          √((∑ t ∈ triples S, order P t ^ 2) * ∑ t ∈ triples S, order Q (mapTriple ψ t) ^ 2) =
        ((con P Q ψ : ℝ) - dis P Q ψ) /
          √((∑ t ∈ triples S, |order P t|) * ∑ t ∈ triples S, |order Q t|) := by
  constructor
  · have h1 : LeastSquares.covariation (triples S) (order P) (order P) =
        #(triples S) * ∑ t ∈ triples S, |order P t| := covariation_order_self P 1
    rw [LeastSquares.correlation, covariation_order, h1, covariation_order_self]
    rcases eq_or_ne (#(triples S) : ℝ) 0 with hT | hT
    · rw [Nat.cast_eq_zero, card_eq_zero] at hT
      simp [hT]
    · rw [mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by positivity),
        mul_div_mul_left _ _ hT]
  · simp only [sq, order_mul_self]
    rw [sum_abs_order_mapTriple, con_sub_dis]
    rfl

/-! ### Bounds and corrections for chance -/

/-- **Section 4.2** (`sec4.2-bounded`): the bound (ii) is a bound on `Con - Dis`, and on its
absolute value. -/
theorem abs_con_sub_dis_le (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    |(con P Q ψ : ℝ) - dis P Q ψ| ≤ (con P Q ψ : ℝ) + dis P Q ψ := by
  have h1 : (0 : ℝ) ≤ con P Q ψ := by positivity
  have h2 : (0 : ℝ) ≤ dis P Q ψ := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **Section 4.2** (`sec4.2-bounded`): the bound (ii) is at most each of the bounds (iii), (iv) and
(i), so that these are bounds on `Con - Dis` too. -/
theorem con_add_dis_le (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    (con P Q ψ : ℝ) + dis P Q ψ ≤ ∑ t ∈ triples S, |order P t| ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤ ∑ t ∈ triples S, |order Q t| ∧
      (con P Q ψ : ℝ) + dis P Q ψ ≤
        (Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2) := by
  have h : ∀ (M : S → S → ℝ) t, |order M t| ≤ 1 := fun M t => by
    rw [abs_order]; split_ifs <;> norm_num
  have h1 : (con P Q ψ : ℝ) + dis P Q ψ ≤ ∑ t ∈ triples S, |order P t| := by
    rw [← bound_ii]
    refine sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h _ _)
  refine ⟨h1, ?_, h1.trans ?_⟩
  · rw [← bound_ii, ← sum_abs_order_mapTriple Q ψ]
    refine sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h _ _)
  · rw [← card_triples, card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun t _ => by simpa using h P t

theorem abs_div_le_one_of_le {x b c : ℝ} (h : |x| ≤ c) (h' : c ≤ b) : |x / b| ≤ 1 := by
  have hb : 0 ≤ b := (abs_nonneg x).trans (h.trans h')
  rw [abs_div, abs_of_nonneg hb]
  exact div_le_one_of_le₀ (h.trans h') hb

/-- **Section 4.2** (`sec4.2-bounded`): each of the bounds (i) to (iv), and the bound of the
geometric mean, leads to an index between -1 and 1. -/
theorem abs_index_le_one (P Q : S → S → ℝ) (ψ : Equiv.Perm S) :
    |((con P Q ψ : ℝ) - dis P Q ψ) /
        ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2))| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / ((con P Q ψ : ℝ) + dis P Q ψ)| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / (∑ t ∈ triples S, |order P t|)| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) / (∑ t ∈ triples S, |order Q t|)| ≤ 1 ∧
      |((con P Q ψ : ℝ) - dis P Q ψ) /
        √((∑ t ∈ triples S, |order P t|) * ∑ t ∈ triples S, |order Q t|)| ≤ 1 := by
  have h := abs_con_sub_dis_le P Q ψ
  obtain ⟨h1, h2, h3⟩ := con_add_dis_le P Q ψ
  refine ⟨abs_div_le_one_of_le h h3, abs_div_le_one_of_le h le_rfl, abs_div_le_one_of_le h h1,
    abs_div_le_one_of_le h h2, abs_div_le_one_of_le h (Real.le_sqrt_of_sq_le ?_)⟩
  have h0 : (0 : ℝ) ≤ (con P Q ψ : ℝ) + dis P Q ψ := by positivity
  rw [sq]
  exact mul_le_mul h1 h2 h0 (h0.trans h1)

/-- **Section 4.2** (`sec4.2-corrected`): the bounds (i), (iii) and (iv), and that of the geometric
mean, do not depend on the permutation, and lead to indices that are corrected for chance: their
expectations are 0. -/
theorem expect_index (P Q : S → S → ℝ) :
    𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) /
        ((Fintype.card S : ℝ) * (Fintype.card S - 1) * (Fintype.card S - 2)) = 0 ∧
      𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order P t| = 0 ∧
      𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) / ∑ t ∈ triples S, |order Q t| = 0 ∧
      𝔼 ψ : Equiv.Perm S, ((con P Q ψ : ℝ) - dis P Q ψ) /
        √((∑ t ∈ triples S, |order P t|) * ∑ t ∈ triples S, |order Q t|) = 0 := by
  simp only [← expect_div, expect_con_sub_dis, zero_div, and_self]

/-- **Section 4.2** (`sec4.2-corrected`): the bound (ii) depends on the permutation, and does not
lead to an index that has the expectation 0: for three objects and the class sizes `(2, 1)` in both
partitions, the expectation of `(Con - Dis) / (Con + Dis)` is `-1/3`. -/
theorem expect_index_ii :
    𝔼 ψ : Equiv.Perm (Fin 3),
      ((con (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ : ℝ) -
          dis (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ) /
        ((con (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ : ℝ) +
          dis (proximity (![0, 0, 1] : Fin 3 → Fin 2) same)
            (proximity (![0, 0, 1] : Fin 3 → Fin 2) same) ψ) = -1 / 3 := by
  set u : Fin 3 → Fin 2 := ![0, 0, 1] with hu
  have hs : classSize u = ![2, 1] := by decide
  have hcell : ∀ ψ : Equiv.Perm (Fin 3), cell u (u ∘ ψ) =
      if u ∘ ψ = u then ![![2, 0], ![0, 1]] else ![![1, 1], ![1, 0]] := by decide
  have h : ∀ ψ : Equiv.Perm (Fin 3),
      ((con (proximity u same) (proximity u same) ψ : ℝ) -
          dis (proximity u same) (proximity u same) ψ) /
        ((con (proximity u same) (proximity u same) ψ : ℝ) +
          dis (proximity u same) (proximity u same) ψ) = if u ∘ ψ = u then 1 else -1 := fun ψ => by
    rw [con_eq, dis_eq, hcell, hs]
    split_ifs <;> norm_num [Fin.sum_univ_two]
  simp only [h]
  have h1 : #{ψ : Equiv.Perm (Fin 3) | u ∘ ψ = u} = 2 := by decide
  have h2 : #{ψ : Equiv.Perm (Fin 3) | ¬ u ∘ ψ = u} = 4 := by decide
  rw [Fintype.expect_eq_sum_div_card, sum_ite, sum_const, sum_const, h1, h2, Fintype.card_perm,
    Fintype.card_fin]
  norm_num [Nat.factorial]

/-- **Section 4.2** (`sec4.2-corrected`): the index with the bound (ii) has no constant expectation
either: for four objects, the class sizes `(2, 2)` in both partitions give `-1/3`, and the sizes
`(3, 1)` give `-1/2`. -/
theorem index_ii_not_corrected :
    ¬ ∃ c : ℝ, ∀ u w : Fin 4 → Fin 2, 𝔼 ψ : Equiv.Perm (Fin 4),
      ((con (proximity u same) (proximity w same) ψ : ℝ) -
          dis (proximity u same) (proximity w same) ψ) /
        ((con (proximity u same) (proximity w same) ψ : ℝ) +
          dis (proximity u same) (proximity w same) ψ) = c := by
  rintro ⟨c, hc⟩
  -- the index is 1 when the two partitions are the same, and -1 otherwise
  have key : ∀ (u : Fin 4 → Fin 2) (I : Equiv.Perm (Fin 4) → Prop) [DecidablePred I] (m : ℕ),
      #{ψ | I ψ} = m → (∀ ψ, ((con (proximity u same) (proximity u same) ψ : ℝ) -
          dis (proximity u same) (proximity u same) ψ) /
        ((con (proximity u same) (proximity u same) ψ : ℝ) +
          dis (proximity u same) (proximity u same) ψ) = if I ψ then 1 else -1) →
      c = (2 * m - 24) / 24 := fun u I _ m hm h => by
    have h2 : (∑ ψ : Equiv.Perm (Fin 4), if I ψ then (1 : ℝ) else -1) = 2 * m - 24 := by
      rw [show (∑ ψ : Equiv.Perm (Fin 4), if I ψ then (1 : ℝ) else -1) =
          ∑ ψ : Equiv.Perm (Fin 4), (2 * (if I ψ then (1 : ℝ) else 0) - 1) from
        sum_congr rfl fun ψ _ => by split_ifs <;> norm_num, sum_sub_distrib, ← mul_sum, sum_boole,
        hm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]
    rw [← hc u u, expect_congr rfl fun ψ _ => h ψ, Fintype.expect_eq_sum_div_card, h2,
      Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have h1 := key ![0, 0, 1, 1] (fun ψ => cell (![0, 0, 1, 1] : Fin 4 → Fin 2)
      ((![0, 0, 1, 1] : Fin 4 → Fin 2) ∘ ψ) 0 0 ≠ 1) 8 (by decide) fun ψ => by
    have hcell : ∀ ψ : Equiv.Perm (Fin 4), cell (![0, 0, 1, 1] : Fin 4 → Fin 2)
        ((![0, 0, 1, 1] : Fin 4 → Fin 2) ∘ ψ) = ![![2, 0], ![0, 2]] ∨
        cell (![0, 0, 1, 1] : Fin 4 → Fin 2) ((![0, 0, 1, 1] : Fin 4 → Fin 2) ∘ ψ) =
          ![![0, 2], ![2, 0]] ∨
        cell (![0, 0, 1, 1] : Fin 4 → Fin 2) ((![0, 0, 1, 1] : Fin 4 → Fin 2) ∘ ψ) =
          ![![1, 1], ![1, 1]] := by decide
    have hs : classSize (![0, 0, 1, 1] : Fin 4 → Fin 2) = ![2, 2] := by decide
    rw [con_eq, dis_eq, hs]
    rcases hcell ψ with h | h | h <;> rw [h] <;> norm_num [Fin.sum_univ_two]
  have h2 := key ![0, 0, 0, 1] (fun ψ => cell (![0, 0, 0, 1] : Fin 4 → Fin 2)
      ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ ψ) 0 0 ≠ 2) 6 (by decide) fun ψ => by
    have hcell : ∀ ψ : Equiv.Perm (Fin 4), cell (![0, 0, 0, 1] : Fin 4 → Fin 2)
        ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ ψ) = ![![3, 0], ![0, 1]] ∨
        cell (![0, 0, 0, 1] : Fin 4 → Fin 2) ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ ψ) =
          ![![2, 1], ![1, 0]] := by decide
    have hs : classSize (![0, 0, 0, 1] : Fin 4 → Fin 2) = ![3, 1] := by decide
    rw [con_eq, dis_eq, hs]
    rcases hcell ψ with h | h <;> rw [h] <;> norm_num [Fin.sum_univ_two]
  rw [h1] at h2
  norm_num at h2

end Hubert1985
