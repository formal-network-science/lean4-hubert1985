module

public import Hubert1985.Basic.Combinatorics.FiberCount
public import Hubert1985.Basic.GroupTheory.PermExpect
public import Mathlib.Algebra.BigOperators.Field

/-! # The moments of the contingency table under the null model (Fowlkes and Mallows 1983)

E. B. Fowlkes and C. L. Mallows, A method for comparing two hierarchical clusterings, Journal of the
American Statistical Association 78 (1983), 553-569, Appendix (p. 568): when the two clusterings are
independent and their cluster sizes are fixed, the matrix `M = [m_{ij}]` of the numbers of common
objects has the generalized hypergeometric distribution, `m_{ij}` has the factorial moments
`E(m_{ij}^{(p)}) = a_i^{(p)} b_j^{(p)} / n^{(p)}`, and hence `T = ∑ m_{ij}^{(2)}` has the mean
`P Q / n^{(2)}`, where `P = ∑ a_i^{(2)}`, `Q = ∑ b_j^{(2)}`, and
`x^{(p)} = x (x - 1) ⋯ (x - p + 1)`.

* `External.FowlkesMallows1983.expect_eq_expect_perm`: the matrix of two random clusterings with
  the given cluster sizes has the law of the matrix of the clusterings `f` and `g ∘ ψ`, for a random
  permutation `ψ` of the objects.
* `External.FowlkesMallows1983.hypergeometric_law`: the probability of each matrix.
* `External.FowlkesMallows1983.factorial_moment` and `External.FowlkesMallows1983.mean_T`.

The source states the law and the factorial moments without a proof; their proofs here are the
formalization's own. The mean of `T` follows from the factorial moments, as in the source. -/

@[expose] public section

open Finset
open scoped BigOperators Nat

namespace External.FowlkesMallows1983

variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- `m_{ij}`: the number of objects common to the `i`-th cluster of one clustering and the `j`-th
cluster of the other. -/
def matching {S ι κ : Type*} [Fintype S] [DecidableEq ι] [DecidableEq κ] (u : S → ι) (v : S → κ)
    (i : ι) (j : κ) : ℕ := #{x | u x = i ∧ v x = j}

/-- `a_i`, or `b_j`: the number of objects of a cluster. -/
def size {S ι : Type*} [Fintype S] [DecidableEq ι] (u : S → ι) (i : ι) : ℕ := #{x | u x = i}

/-- The pairs of clusterings with the cluster sizes of `u` and `v`. The two clusterings are
independent when a pair is picked uniformly. -/
def fixedSizes (u : S → ι) (v : S → κ) : Finset ((S → ι) × (S → κ)) :=
  {p | size p.1 = size u ∧ size p.2 = size v}

omit [DecidableEq S] in
theorem sum_size (u : S → ι) : ∑ i, size u i = Fintype.card S := by
  simp only [size]
  rw [← card_univ, card_eq_sum_card_fiberwise (f := u) (t := univ) (by simp)]

omit [DecidableEq S] [Fintype ι] in
theorem sum_matching_right (u : S → ι) (v : S → κ) (i : ι) :
    ∑ j, matching u v i j = size u i := by
  simp only [matching, size]
  rw [card_eq_sum_card_fiberwise (s := {x | u x = i}) (f := v) (t := univ) (by simp)]
  simp only [filter_filter]

omit [DecidableEq S] [Fintype κ] in
theorem sum_matching_left (u : S → ι) (v : S → κ) (j : κ) :
    ∑ i, matching u v i j = size v j := by
  simp only [matching, size]
  rw [card_eq_sum_card_fiberwise (s := {x | v x = j}) (f := u) (t := univ) (by simp)]
  simp only [filter_filter, and_comm]

omit [DecidableEq S] [Fintype ι] [Fintype κ] in
theorem matching_comp_comp (u : S → ι) (v : S → κ) (σ ψ : Equiv.Perm S) :
    matching (u ∘ σ) (v ∘ ψ) = matching u (v ∘ (ψ * σ⁻¹ : Equiv.Perm S)) := by
  funext i j
  rw [matching, matching]
  refine card_equiv σ fun x => ?_
  rw [mem_filter, mem_filter]
  simp

omit [DecidableEq S] [Fintype ι] in
theorem size_comp (u : S → ι) (σ : Equiv.Perm S) : size (u ∘ σ) = size u :=
  funext fun i => Equiv.Perm.card_filter_comp_eq u σ i

/-- The average over the clusterings with the cluster sizes of `v` is the average over the
clusterings `v ∘ ψ`, for the permutations `ψ` of the objects. -/
theorem expect_size_eq (v : S → κ) (G : (S → κ) → ℝ) :
    𝔼 v' with size v' = size v, G v' = 𝔼 ψ : Equiv.Perm S, G (v ∘ ψ) := by
  rw [Equiv.Perm.expect_comp]
  refine expect_congr (filter_congr fun g _ => ?_) fun _ _ => rfl
  exact funext_iff

/-- The matrix of two random clusterings with the given cluster sizes has the law of the matrix of
the clusterings `u` and `v ∘ ψ`, for a random permutation `ψ`. -/
theorem expect_eq_expect_perm (u : S → ι) (v : S → κ) (F : (ι → κ → ℕ) → ℝ) :
    𝔼 p ∈ fixedSizes u v, F (matching p.1 p.2) =
      𝔼 ψ : Equiv.Perm S, F (matching u (v ∘ ψ)) := by
  have h : fixedSizes u v = ({u' | size u' = size u} : Finset (S → ι)) ×ˢ
      ({v' | size v' = size v} : Finset (S → κ)) := by
    ext p; simp [fixedSizes]
  rw [h, expect_product' _ _ fun u' v' => F (matching u' v'), expect_size_eq u]
  simp_rw [expect_size_eq v]
  have h2 : ∀ σ : Equiv.Perm S, 𝔼 ψ : Equiv.Perm S, F (matching (u ∘ σ) (v ∘ ψ)) =
      𝔼 ψ : Equiv.Perm S, F (matching u (v ∘ ψ)) := fun σ => by
    simp_rw [matching_comp_comp]
    exact Fintype.expect_equiv (Equiv.mulRight σ⁻¹) _ _ fun ψ => rfl
  simp_rw [h2, Fintype.expect_const]

/-! ### The law of the matrix -/

/-- The clusterings `v'` whose matrix with `u` is `t`, counted cluster by cluster. -/
theorem card_filter_matching_eq (u : S → ι) (t : ι → κ → ℕ) (ht : ∀ i, ∑ j, t i j = size u i) :
    #{v' : S → κ | matching u v' = t} * ∏ i, ∏ j, (t i j)! = ∏ i, (size u i)! := by
  let e : (S → κ) ≃ ∀ i, {x // u x = i} → κ :=
    ((Equiv.sigmaFiberEquiv u).symm.arrowCongr (Equiv.refl κ)).trans (Equiv.piCurry fun _ _ => κ)
  have he : ∀ v' i x, e v' i x = v' x := fun _ _ _ => rfl
  have h1 : #{v' : S → κ | matching u v' = t} =
      #(Fintype.piFinset fun i => ({g | ∀ j, #{x | g x = j} = t i j} :
        Finset ({x // u x = i} → κ))) := by
    refine card_equiv e fun v' => ?_
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, he]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have : matching u v' i j = #{x : {x // u x = i} | v' x = j} := by
      rw [matching, ← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    rw [this]
  rw [h1, Fintype.card_piFinset, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_filter_card_fiber_mul_prod_factorial (t i) (by
    rw [ht, size, Fintype.card_subtype]), Fintype.card_subtype, size]

/-- **Fowlkes and Mallows (1983)** (`fm1983:law`): the generalized hypergeometric distribution:
for independent clusterings with fixed cluster sizes `a_i` and `b_j`, the matrix `t` with these row
and column sums has the probability `∏ a_i! ∏ b_j! / (n! ∏ t_{ij}!)`. -/
theorem hypergeometric_law (u : S → ι) (v : S → κ) (t : ι → κ → ℕ)
    (hrow : ∀ i, ∑ j, t i j = size u i) (hcol : ∀ j, ∑ i, t i j = size v j) :
    𝔼 p ∈ fixedSizes u v, (if matching p.1 p.2 = t then (1 : ℝ) else 0) =
      (∏ i, ((size u i)! : ℝ)) * (∏ j, ((size v j)! : ℝ)) /
        ((Fintype.card S)! * ∏ i, ∏ j, ((t i j)! : ℝ)) := by
  rw [expect_eq_expect_perm u v fun c => if c = t then 1 else 0,
    ← expect_size_eq v fun v' => if matching u v' = t then 1 else 0, expect_eq_sum_div_card,
    sum_boole, filter_filter]
  have h1 : ({v' : S → κ | size v' = size v ∧ matching u v' = t} : Finset (S → κ)) =
      ({v' | matching u v' = t} : Finset (S → κ)) := by
    refine filter_congr fun (v' : S → κ) _ => ⟨And.right, fun h => ⟨funext fun j => ?_, h⟩⟩
    rw [← sum_matching_left u v' j, h, hcol]
  have h2 := card_filter_matching_eq u t hrow
  have h3 := Fintype.card_filter_card_fiber_mul_prod_factorial (α := S) (size v)
    (sum_size v)
  have h4 : ({g : S → κ | ∀ b, #{a | g a = b} = size v b} : Finset (S → κ)) =
      ({v' | size v' = size v} : Finset (S → κ)) :=
    filter_congr fun g _ => funext_iff.symm
  rw [h4] at h3
  rw [h1]
  have h2' : (#{v' : S → κ | matching u v' = t} : ℝ) * ∏ i, ∏ j, ((t i j)! : ℝ) =
      ∏ i, ((size u i)! : ℝ) := by exact_mod_cast h2
  have h3' : (#{v' : S → κ | size v' = size v} : ℝ) * ∏ j, ((size v j)! : ℝ) =
      (Fintype.card S)! := by exact_mod_cast h3
  have p1 : (∏ i, ∏ j, ((t i j)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => by positivity
  have p2 : (∏ j, ((size v j)! : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => by positivity
  have p3 : ((Fintype.card S)! : ℝ) ≠ 0 := by positivity
  have p4 : (#{v' : S → κ | size v' = size v} : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h3'; exact p3 h3'.symm
  rw [← h2', ← h3']
  field_simp

/-- **Fowlkes and Mallows (1983)** (`fm1983:law`): the row and column sums of the matrix are
the cluster sizes. -/
theorem margins (u : S → ι) (v : S → κ) {p : (S → ι) × (S → κ)} (hp : p ∈ fixedSizes u v) :
    (∀ i, ∑ j, matching p.1 p.2 i j = size u i) ∧ ∀ j, ∑ i, matching p.1 p.2 i j = size v j := by
  obtain ⟨h1, h2⟩ : size p.1 = size u ∧ size p.2 = size v := by
    simpa [fixedSizes] using hp
  exact ⟨fun i => by rw [sum_matching_right, h1], fun j => by rw [sum_matching_left, h2]⟩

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

/-- **Fowlkes and Mallows (1983)** (`fm1983:moments`): the factorial moments of the entries:
`E(m_{ij}^{(p)}) = a_i^{(p)} b_j^{(p)} / n^{(p)}`. -/
theorem factorial_moment (u : S → ι) (v : S → κ) (p : ℕ) (i : ι) (j : κ) :
    𝔼 q ∈ fixedSizes u v, ((matching q.1 q.2 i j).descFactorial p : ℝ) =
      ((size u i).descFactorial p : ℝ) * (size v j).descFactorial p /
        (Fintype.card S).descFactorial p := by
  rw [expect_eq_expect_perm u v fun c => ((c i j).descFactorial p : ℝ)]
  have hu : ((size u i).descFactorial p : ℝ) = #{e : Fin p ↪ S | ∀ k, u (e k) = i} := by
    rw [size, descFactorial_card, Fintype.card_subtype]
  have hv : ((size v j).descFactorial p : ℝ) = #{e : Fin p ↪ S | ∀ k, v (e k) = j} := by
    rw [size, descFactorial_card, Fintype.card_subtype]
  have h1 : ∀ ψ : Equiv.Perm S, ((matching u (v ∘ ψ) i j).descFactorial p : ℝ) =
      ∑ e : Fin p ↪ S, if ∀ k, u (e k) = i then
        (if ∀ k, v ((e.trans ψ.toEmbedding) k) = j then (1 : ℝ) else 0) else 0 := fun ψ => by
    rw [matching, descFactorial_card, Fintype.card_subtype, ← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    simp only [Function.comp_apply, forall_and, ite_and]
    rfl
  simp_rw [h1]
  rw [expect_sum_comm]
  have h2 : ∀ e : Fin p ↪ S, (𝔼 ψ : Equiv.Perm S, if ∀ k, u (e k) = i then
        (if ∀ k, v ((e.trans ψ.toEmbedding) k) = j then (1 : ℝ) else 0) else 0) =
      (if ∀ k, u (e k) = i then (1 : ℝ) else 0) *
        ((size v j).descFactorial p / (Fintype.card S).descFactorial p) := fun e => by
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
    𝔼 q ∈ fixedSizes u v, ∑ i, ∑ j, ((matching q.1 q.2 i j).descFactorial 2 : ℝ) =
      (∑ i, ((size u i).descFactorial 2 : ℝ)) * (∑ j, ((size v j).descFactorial 2 : ℝ)) /
        (Fintype.card S).descFactorial 2 := by
  simp_rw [expect_sum_comm, factorial_moment, sum_mul_sum, sum_div]

end External.FowlkesMallows1983
