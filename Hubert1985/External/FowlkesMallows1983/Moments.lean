module

public import Hubert1985.Basic.Combinatorics.FiberCount
public import Hubert1985.Basic.GroupTheory.PermExpect
public import Hubert1985.RandIndex.PairTypes

/-! # The moments of the contingency table under the null model (Fowlkes and Mallows 1983)

E. B. Fowlkes and C. L. Mallows, A method for comparing two hierarchical clusterings, Journal of the
American Statistical Association 78 (1983), 553-569, Appendix (p. 568): when the two clusterings are
independent and their cluster sizes are fixed, the matrix `M = [m_{ij}]` of the numbers of common
objects has the generalized hypergeometric distribution, `m_{ij}` has the factorial moments
`E(m_{ij}^{(p)}) = a_i^{(p)} b_j^{(p)} / n^{(p)}`, and hence `T = ∑ m_{ij}^{(2)}` has the mean
`P Q / n^{(2)}`, where `P = ∑ a_i^{(2)}`, `Q = ∑ b_j^{(2)}`, and
`x^{(p)} = x (x - 1) ⋯ (x - p + 1)`.

* `nullMean_eq_expect_perm`: the table of a random pair of partitions has the law of the table of
  `U` and `V ∘ ψ`, for a random permutation `ψ`.
* `FowlkesMallows1983.hypergeometric_law`: the probability of each table.
* `FowlkesMallows1983.factorial_moment` and `FowlkesMallows1983.mean_T`. -/

@[expose] public section

open Finset
open scoped BigOperators Nat

namespace Hubert1985

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
theorem cell_comp_comp (u : S → ι) (v : S → κ) (σ ψ : Equiv.Perm S) :
    cell (u ∘ σ) (v ∘ ψ) = cell u (v ∘ (ψ * σ⁻¹ : Equiv.Perm S)) := by
  funext i j
  rw [cell, cell]
  refine card_equiv σ fun x => ?_
  rw [mem_filter, mem_filter]
  simp

omit [DecidableEq S] [Fintype ι] in
theorem classSize_comp (u : S → ι) (σ : Equiv.Perm S) : classSize (u ∘ σ) = classSize u :=
  funext fun i => Equiv.Perm.card_filter_comp_eq u σ i

/-- The average over the partitions with the class sizes of `V` is the average over the partitions
`V ∘ ψ`, for the permutations `ψ` of the objects. -/
theorem expect_classSize_eq (v : S → κ) (G : (S → κ) → ℝ) :
    𝔼 v' with classSize v' = classSize v, G v' = 𝔼 ψ : Equiv.Perm S, G (v ∘ ψ) := by
  rw [Equiv.Perm.expect_comp]
  refine expect_congr (filter_congr fun g _ => ?_) fun _ _ => rfl
  exact funext_iff

/-- **Section 3.2** (`sec3.2-partitions`): the null model is an average over the permutations of the
rows: the table of a random pair of partitions has the law of the table of `U` and `V ∘ ψ`. -/
theorem nullMean_eq_expect_perm (u : S → ι) (v : S → κ) (F : (ι → κ → ℕ) → ℝ) :
    nullMean u v (fun u' v' => F (cell u' v')) = 𝔼 ψ : Equiv.Perm S, F (cell u (v ∘ ψ)) := by
  have h : nullModel u v = ({u' | classSize u' = classSize u} : Finset (S → ι)) ×ˢ
      ({v' | classSize v' = classSize v} : Finset (S → κ)) := by
    ext p; simp [nullModel]
  rw [nullMean, h, expect_product' _ _ fun u' v' => F (cell u' v'), expect_classSize_eq u]
  simp_rw [expect_classSize_eq v]
  have h2 : ∀ σ : Equiv.Perm S, 𝔼 ψ : Equiv.Perm S, F (cell (u ∘ σ) (v ∘ ψ)) =
      𝔼 ψ : Equiv.Perm S, F (cell u (v ∘ ψ)) := fun σ => by
    simp_rw [cell_comp_comp]
    exact Fintype.expect_equiv (Equiv.mulRight σ⁻¹) _ _ fun ψ => rfl
  simp_rw [h2, Fintype.expect_const]

theorem nullModel_nonempty (u : S → ι) (v : S → κ) : (nullModel u v).Nonempty :=
  ⟨(u, v), by simp [nullModel]⟩

namespace FowlkesMallows1983

/-! ### The law of the table -/

/-- The partitions `V'` whose table with `U` is `t`, counted class by class. -/
theorem card_filter_cell_eq (u : S → ι) (t : ι → κ → ℕ) (ht : ∀ i, ∑ j, t i j = classSize u i) :
    #{v' : S → κ | cell u v' = t} * ∏ i, ∏ j, (t i j)! = ∏ i, (classSize u i)! := by
  let e : (S → κ) ≃ ∀ i, {x // u x = i} → κ :=
    ((Equiv.sigmaFiberEquiv u).symm.arrowCongr (Equiv.refl κ)).trans (Equiv.piCurry fun _ _ => κ)
  have he : ∀ v' i x, e v' i x = v' x := fun _ _ _ => rfl
  have h1 : #{v' : S → κ | cell u v' = t} =
      #(Fintype.piFinset fun i => ({g | ∀ j, #{x | g x = j} = t i j} :
        Finset ({x // u x = i} → κ))) := by
    refine card_equiv e fun v' => ?_
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, he]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have : cell u v' i j = #{x : {x // u x = i} | v' x = j} := by
      rw [cell, ← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    rw [this]
  rw [h1, Fintype.card_piFinset, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_filter_card_fiber_mul_prod_factorial (t i) (by
    rw [ht, classSize, Fintype.card_subtype]), Fintype.card_subtype, classSize]

/-- **Fowlkes and Mallows (1983)** (`fm1983:law`): the generalized hypergeometric distribution:
under the null model, the table `t` with the margins of the table of `U` and `V` has the probability
`∏ n_{i.}! ∏ n_{.j}! / (n! ∏ t_{ij}!)`. -/
theorem hypergeometric_law (u : S → ι) (v : S → κ) (t : ι → κ → ℕ)
    (hrow : ∀ i, ∑ j, t i j = classSize u i) (hcol : ∀ j, ∑ i, t i j = classSize v j) :
    nullMean u v (fun u' v' => if cell u' v' = t then 1 else 0) =
      (∏ i, ((classSize u i)! : ℝ)) * (∏ j, ((classSize v j)! : ℝ)) /
        ((Fintype.card S)! * ∏ i, ∏ j, ((t i j)! : ℝ)) := by
  rw [nullMean_eq_expect_perm u v fun c => if c = t then 1 else 0,
    ← expect_classSize_eq v fun v' => if cell u v' = t then 1 else 0, expect_eq_sum_div_card,
    sum_boole, filter_filter]
  have h1 : ({v' : S → κ | classSize v' = classSize v ∧ cell u v' = t} : Finset (S → κ)) =
      ({v' | cell u v' = t} : Finset (S → κ)) := by
    refine filter_congr fun (v' : S → κ) _ => ⟨And.right, fun h => ⟨funext fun j => ?_, h⟩⟩
    rw [← table1_column u v' j, h, hcol]
  have h2 := card_filter_cell_eq u t hrow
  have h3 := Fintype.card_filter_card_fiber_mul_prod_factorial (α := S) (classSize v)
    (sum_classSize v)
  have h4 : ({g : S → κ | ∀ b, #{a | g a = b} = classSize v b} : Finset (S → κ)) =
      ({v' | classSize v' = classSize v} : Finset (S → κ)) :=
    filter_congr fun g _ => funext_iff.symm
  rw [h4] at h3
  rw [h1]
  have h2' : (#{v' : S → κ | cell u v' = t} : ℝ) * ∏ i, ∏ j, ((t i j)! : ℝ) =
      ∏ i, ((classSize u i)! : ℝ) := by exact_mod_cast h2
  have h3' : (#{v' : S → κ | classSize v' = classSize v} : ℝ) * ∏ j, ((classSize v j)! : ℝ) =
      (Fintype.card S)! := by exact_mod_cast h3
  have p1 : (∏ i, ∏ j, ((t i j)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => by positivity
  have p2 : (∏ j, ((classSize v j)! : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => by positivity
  have p3 : ((Fintype.card S)! : ℝ) ≠ 0 := by positivity
  have p4 : (#{v' : S → κ | classSize v' = classSize v} : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h3'; exact p3 h3'.symm
  rw [← h2', ← h3']
  field_simp

/-- **Fowlkes and Mallows (1983)** (`fm1983:law`): under the null model, every table has the margins
of the table of `U` and `V`. -/
theorem margins (u : S → ι) (v : S → κ) {p : (S → ι) × (S → κ)} (hp : p ∈ nullModel u v) :
    (∀ i, ∑ j, cell p.1 p.2 i j = classSize u i) ∧ ∀ j, ∑ i, cell p.1 p.2 i j = classSize v j := by
  obtain ⟨h1, h2⟩ : classSize p.1 = classSize u ∧ classSize p.2 = classSize v := by
    simpa [nullModel] using hp
  exact ⟨fun i => by rw [table1_row, h1], fun j => by rw [table1_column, h2]⟩

/-! ### The factorial moments -/

omit [DecidableEq S] in
/-- `m^{(p)}` is the number of `p`-tuples of distinct elements of a set of size `m`. -/
theorem descFactorial_card (q : S → Prop) [DecidablePred q] (p : ℕ) :
    (#{x | q x}).descFactorial p = Fintype.card {e : Fin p ↪ S // ∀ k, q (e k)} := by
  rw [← Fintype.card_subtype, ← Fintype.card_fin p, ← Fintype.card_embedding_eq, Fintype.card_fin]
  exact Fintype.card_congr
    { toFun := fun e => ⟨e.trans (Function.Embedding.subtype _), fun k => (e k).2⟩
      invFun := fun e => ⟨fun k => ⟨e.1 k, e.2 k⟩, fun a b h => e.1.injective (by simpa using h)⟩
      left_inv := fun e => by ext; rfl
      right_inv := fun e => by ext; rfl }

/-- **Fowlkes and Mallows (1983)** (`fm1983:moments`): the factorial moments of the cells:
`E(m_{ij}^{(p)}) = a_i^{(p)} b_j^{(p)} / n^{(p)}`. -/
theorem factorial_moment (u : S → ι) (v : S → κ) (p : ℕ) (i : ι) (j : κ) :
    nullMean u v (fun u' v' => ((cell u' v' i j).descFactorial p : ℝ)) =
      ((classSize u i).descFactorial p : ℝ) * (classSize v j).descFactorial p /
        (Fintype.card S).descFactorial p := by
  rw [nullMean_eq_expect_perm u v fun c => ((c i j).descFactorial p : ℝ)]
  have hu : ((classSize u i).descFactorial p : ℝ) = #{e : Fin p ↪ S | ∀ k, u (e k) = i} := by
    rw [classSize, descFactorial_card, Fintype.card_subtype]
  have hv : ((classSize v j).descFactorial p : ℝ) = #{e : Fin p ↪ S | ∀ k, v (e k) = j} := by
    rw [classSize, descFactorial_card, Fintype.card_subtype]
  have h1 : ∀ ψ : Equiv.Perm S, ((cell u (v ∘ ψ) i j).descFactorial p : ℝ) =
      ∑ e : Fin p ↪ S, if ∀ k, u (e k) = i then
        (if ∀ k, v ((e.trans ψ.toEmbedding) k) = j then (1 : ℝ) else 0) else 0 := fun ψ => by
    rw [cell, descFactorial_card, Fintype.card_subtype, ← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    simp only [Function.comp_apply, forall_and, ite_and]
    rfl
  simp_rw [h1]
  rw [expect_sum_comm]
  have h2 : ∀ e : Fin p ↪ S, (𝔼 ψ : Equiv.Perm S, if ∀ k, u (e k) = i then
        (if ∀ k, v ((e.trans ψ.toEmbedding) k) = j then (1 : ℝ) else 0) else 0) =
      (if ∀ k, u (e k) = i then (1 : ℝ) else 0) *
        ((classSize v j).descFactorial p / (Fintype.card S).descFactorial p) := fun e => by
    split_ifs with h
    · rw [Equiv.Perm.expect_embedding e fun g => if ∀ k, v (g k) = j then (1 : ℝ) else 0,
        Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_embedding_eq, Fintype.card_fin,
        hv, one_mul]
    · simp
  simp_rw [h2]
  rw [← sum_mul, sum_boole, hu, mul_div_assoc]

/-- **Fowlkes and Mallows (1983)** (`fm1983:moments`): the mean of `T`:
`E(∑ m_{ij}^{(2)}) = ∑ a_i^{(2)} ∑ b_j^{(2)} / n^{(2)}`. -/
theorem mean_T (u : S → ι) (v : S → κ) :
    nullMean u v (fun u' v' => ∑ i, ∑ j, ((cell u' v' i j).descFactorial 2 : ℝ)) =
      (∑ i, ((classSize u i).descFactorial 2 : ℝ)) * (∑ j, ((classSize v j).descFactorial 2 : ℝ)) /
        (Fintype.card S).descFactorial 2 := by
  rw [nullMean]
  simp_rw [expect_sum_comm]
  have := fun i j => factorial_moment u v 2 i j
  simp only [nullMean] at this
  simp_rw [this, sum_mul_sum, sum_div]

end FowlkesMallows1983

end Hubert1985
