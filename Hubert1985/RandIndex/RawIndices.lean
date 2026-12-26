module

public import Hubert1985.RandIndex.Chance

/-! # Section 2: the raw indices are not corrected for chance

None of the raw indices has a constant expectation under the null model. Each lies within fixed
bounds. The marginal sums can keep Rand's index from reaching its upper bound. -/

@[expose] public section

open Finset

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The raw indices of Section 2, in the order of the paper: `A / C(n, 2)`, `D / C(n, 2)`,
`(A - D) / C(n, 2)`, the two indices of Wallace, and the measure of Fowlkes and Mallows. -/
noncomputable def rawIndex (k : Fin 6) (u : S → ι) (v : S → κ) : ℝ :=
  ![agreements u v / numPairs S, disagreements u v / numPairs S,
    ((agreements u v : ℝ) - disagreements u v) / numPairs S, withinBoth u v / within u,
    withinBoth u v / within v, withinBoth u v / √(within u * within v)] k

/-! ### Expectations -/

section Expectations

variable [DecidableEq S]

theorem nullMean_disagreements (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => disagreements u' v' / numPairs S) =
      1 - nullMean u v fun u' v' => agreements u' v' / numPairs S := by
  have hN := (numPairs_pos hn).ne'
  rw [nullMean_congr u v (g := fun u' v' => -1 * (agreements u' v' / numPairs S) + 1)
    fun u' v' _ _ => by
      have h : (agreements u' v' : ℝ) + disagreements u' v' = numPairs S := by
        rw [numPairs]; exact_mod_cast agreements_add_disagreements u' v'
      rw [← eq_sub_iff_add_eq'] at h
      rw [h]; field_simp; ring, nullMean_linear]
  ring

theorem nullMean_difference (hn : 2 ≤ Fintype.card S) (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ((agreements u' v' : ℝ) - disagreements u' v') / numPairs S) =
      2 * (nullMean u v fun u' v' => agreements u' v' / numPairs S) - 1 := by
  have hN := (numPairs_pos hn).ne'
  rw [nullMean_congr u v (g := fun u' v' => 2 * (agreements u' v' / numPairs S) + -1)
    fun u' v' _ _ => by
      have h : (agreements u' v' : ℝ) + disagreements u' v' = numPairs S := by
        rw [numPairs]; exact_mod_cast agreements_add_disagreements u' v'
      rw [← eq_sub_iff_add_eq'] at h
      rw [h]; field_simp; ring, nullMean_linear]
  ring

theorem nullMean_wallace (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => withinBoth u' v' / within u') =
      within u * within v / numPairs S / within u := by
  rw [nullMean_congr u v (g := fun u' v' => (within u)⁻¹ * withinBoth u' v' + 0)
    fun u' v' h _ => by rw [within_eq_of_classSize_eq h]; ring, nullMean_linear, equation2]
  ring

theorem nullMean_wallace' (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => withinBoth u' v' / within v') =
      within u * within v / numPairs S / within v := by
  rw [nullMean_congr u v (g := fun u' v' => (within v)⁻¹ * withinBoth u' v' + 0)
    fun u' v' _ h => by rw [within_eq_of_classSize_eq h]; ring, nullMean_linear, equation2]
  ring

theorem nullMean_fowlkesMallows (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => withinBoth u' v' / √(within u' * within v')) =
      within u * within v / numPairs S / √(within u * within v) := by
  rw [nullMean_congr u v (g := fun u' v' => (√(within u * within v))⁻¹ * withinBoth u' v' + 0)
    fun u' v' h h' => by
      rw [within_eq_of_classSize_eq h, within_eq_of_classSize_eq h']; ring,
    nullMean_linear, equation2]
  ring

end Expectations

/-- **Section 2** (`sec2-uncorrected`): none of the raw indices is corrected for chance. The
expectation of each under the null model depends on the partitions, already for two classes and four
objects: it differs between the class sizes `(2, 2)` and `(3, 1)`. -/
theorem rawIndex_not_corrected (k : Fin 6) :
    ¬ ∃ c : ℝ, ∀ u v : Fin 4 → Fin 2, nullMean u v (rawIndex k) = c := by
  rintro ⟨c, hc⟩
  have h1 := hc ![0, 0, 1, 1] ![0, 0, 1, 1]
  have h2 := hc ![0, 0, 0, 1] ![0, 0, 0, 1]
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hN : numPairs (Fin 4) = 6 := by rw [numPairs]; norm_num [Nat.choose]
  have w1 : within (![0, 0, 1, 1] : Fin 4 → Fin 2) = 2 := by
    rw [within, show classSize (![0, 0, 1, 1] : Fin 4 → Fin 2) = ![2, 2] by decide]
    norm_num [Fin.sum_univ_two]
  have w2 : within (![0, 0, 0, 1] : Fin 4 → Fin 2) = 3 := by
    rw [within, show classSize (![0, 0, 0, 1] : Fin 4 → Fin 2) = ![3, 1] by decide]
    norm_num [Fin.sum_univ_two, Nat.choose]
  have s1 : √((2 : ℝ) * 2) = 2 := Real.sqrt_mul_self (by norm_num)
  have s2 : √((3 : ℝ) * 3) = 3 := Real.sqrt_mul_self (by norm_num)
  rw [← h2] at h1
  fin_cases k
  · change nullMean _ _ (fun u' v' => agreements u' v' / numPairs (Fin 4)) =
      nullMean _ _ (fun u' v' => agreements u' v' / numPairs (Fin 4)) at h1
    rw [equation3 hn, equation3 hn, w1, w2, hN] at h1
    norm_num at h1
  · change nullMean _ _ (fun u' v' => disagreements u' v' / numPairs (Fin 4)) =
      nullMean _ _ (fun u' v' => disagreements u' v' / numPairs (Fin 4)) at h1
    rw [nullMean_disagreements hn, nullMean_disagreements hn, equation3 hn, equation3 hn, w1, w2,
      hN] at h1
    norm_num at h1
  · change nullMean _ _ (fun u' v' => ((agreements u' v' : ℝ) - disagreements u' v') /
        numPairs (Fin 4)) = nullMean _ _ (fun u' v' => ((agreements u' v' : ℝ) -
          disagreements u' v') / numPairs (Fin 4)) at h1
    rw [nullMean_difference hn, nullMean_difference hn, equation3 hn, equation3 hn, w1, w2,
      hN] at h1
    norm_num at h1
  · change nullMean _ _ (fun u' v' => withinBoth u' v' / within u') =
      nullMean _ _ (fun u' v' => withinBoth u' v' / within u') at h1
    rw [nullMean_wallace, nullMean_wallace, w1, w2, hN] at h1
    norm_num at h1
  · change nullMean _ _ (fun u' v' => withinBoth u' v' / within v') =
      nullMean _ _ (fun u' v' => withinBoth u' v' / within v') at h1
    rw [nullMean_wallace', nullMean_wallace', w1, w2, hN] at h1
    norm_num at h1
  · change nullMean _ _ (fun u' v' => withinBoth u' v' / √(within u' * within v')) =
      nullMean _ _ (fun u' v' => withinBoth u' v' / √(within u' * within v')) at h1
    rw [nullMean_fowlkesMallows, nullMean_fowlkesMallows, w1, w2, hN, s1, s2] at h1
    norm_num at h1

/-! ### Bounds -/

omit [Fintype ι] [Fintype κ] in
theorem agreements_add_disagreements_cast (u : S → ι) (v : S → κ) :
    (agreements u v : ℝ) + disagreements u v = numPairs S := by
  rw [numPairs]; exact_mod_cast agreements_add_disagreements u v

omit [Fintype ι] [Fintype κ] in
/-- **Section 2** (`sec2-bounds`): the raw indices lie within fixed bounds. Rand's index is between
0 and 1. -/
theorem rand_mem_Icc (u : S → ι) (v : S → κ) :
    (agreements u v : ℝ) / numPairs S ∈ Set.Icc 0 1 := by
  have h := agreements_add_disagreements_cast u v
  have hD : (0 : ℝ) ≤ disagreements u v := by positivity
  exact ⟨div_nonneg (by positivity) numPairs_nonneg,
    div_le_one_of_le₀ (by linarith) numPairs_nonneg⟩

omit [Fintype ι] [Fintype κ] in
/-- **Section 2** (`sec2-bounds`): `D / C(n, 2)` is between 0 and 1. -/
theorem disagreement_mem_Icc (u : S → ι) (v : S → κ) :
    (disagreements u v : ℝ) / numPairs S ∈ Set.Icc 0 1 := by
  have h := agreements_add_disagreements_cast u v
  have hA : (0 : ℝ) ≤ agreements u v := by positivity
  exact ⟨div_nonneg (by positivity) numPairs_nonneg,
    div_le_one_of_le₀ (by linarith) numPairs_nonneg⟩

omit [Fintype ι] [Fintype κ] in
/-- **Section 2** (`sec2-bounds`): `(A - D) / C(n, 2)` is between -1 and 1. -/
theorem difference_mem_Icc (u : S → ι) (v : S → κ) :
    ((agreements u v : ℝ) - disagreements u v) / numPairs S ∈ Set.Icc (-1) 1 := by
  have h1 := rand_mem_Icc u v
  have h2 := disagreement_mem_Icc u v
  rw [sub_div]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- **Section 2** (`sec2-bounds`): Wallace's first index is between 0 and 1. -/
theorem wallace_mem_Icc (u : S → ι) (v : S → κ) : withinBoth u v / within u ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (withinBoth_nonneg u v) (within_nonneg u),
    div_le_one_of_le₀ (withinBoth_le_left u v) (within_nonneg u)⟩

/-- **Section 2** (`sec2-bounds`): Wallace's second index is between 0 and 1. -/
theorem wallace_mem_Icc' (u : S → ι) (v : S → κ) : withinBoth u v / within v ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (withinBoth_nonneg u v) (within_nonneg v),
    div_le_one_of_le₀ (withinBoth_le_right u v) (within_nonneg v)⟩

/-- **Section 2** (`sec2-bounds`): the measure of Fowlkes and Mallows is between 0 and 1. -/
theorem fowlkesMallows_mem_Icc (u : S → ι) (v : S → κ) :
    withinBoth u v / √(within u * within v) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (withinBoth_nonneg u v) (Real.sqrt_nonneg _),
    div_le_one_of_le₀ (withinBoth_le_sqrt u v) (Real.sqrt_nonneg _)⟩

/-- **Section 2** (`sec2-bounds`): the marginal sums can keep a raw index from its bound: Rand's
index is less than 1 for all the partitions with given class sizes when
`∑ C(n_{i.}, 2) ≠ ∑ C(n_{.j}, 2)`. -/
theorem rand_lt_one (u : S → ι) (v : S → κ) (h : within u ≠ within v) :
    (agreements u v : ℝ) / numPairs S < 1 := by
  have hn : 2 ≤ Fintype.card S := by
    by_contra hn
    have h0 : ∀ {x : ℝ}, 0 ≤ x → x ≤ numPairs S → x = 0 := fun h1 h2 =>
      le_antisymm (numPairs_eq_zero hn ▸ h2) h1
    exact h ((h0 (within_nonneg u) (within_le_numPairs u)).trans
      (h0 (within_nonneg v) (within_le_numPairs v)).symm)
  rw [div_lt_one (numPairs_pos hn), equation1_choose]
  linarith [withinBoth_le_min u v, (min_within_lt_mean_iff u v).mpr h]

end Hubert1985
