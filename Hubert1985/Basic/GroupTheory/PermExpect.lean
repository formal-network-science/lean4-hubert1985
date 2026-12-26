module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Averages over a random permutation

For a finite group `G` that acts transitively on a finite type `X`, the average of `F (g • x)` over
`g : G` is the average of `F` over `X`, whatever `x` is (`MulAction.expect_smul`). For the group of
the permutations of a finite type:

* the average of a function of the images of finitely many distinct points is its average over all
  injective choices of the images (`Equiv.Perm.expect_embedding`);
* the average of `f (ψ r) (ψ s)`, for `r ≠ s`, is the average of `f` over the ordered pairs of
  distinct points (`Equiv.Perm.expect_apply_apply`);
* the average of a function of `ψ r`, `ψ s` and `ψ t` that changes its sign when its last two
  arguments are exchanged is zero (`Equiv.Perm.expect_eq_zero_of_antisymm`). -/

@[expose] public section

open Finset
open scoped BigOperators

namespace MulAction

/-- The average over a finite group acting transitively on a finite type, along the orbit of a
point, is the average over the type. -/
theorem expect_smul {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [IsPretransitive G X] (x : X) (F : X → ℝ) : 𝔼 g : G, F (g • x) = 𝔼 y, F y := by
  -- the average does not depend on the point
  have hconst : ∀ y, 𝔼 g : G, F (g • y) = 𝔼 g : G, F (g • x) := by
    intro y
    obtain ⟨h, rfl⟩ := exists_smul_eq G x y
    exact Fintype.expect_equiv (Equiv.mulRight h) _ _ fun g => by simp [mul_smul]
  have : Nonempty X := ⟨x⟩
  calc 𝔼 g : G, F (g • x) = 𝔼 y : X, 𝔼 g : G, F (g • y) := by
        simp only [hconst, Fintype.expect_const]
    _ = 𝔼 g : G, 𝔼 y : X, F (g • y) := expect_comm _ _ _
    _ = 𝔼 _g : G, 𝔼 y : X, F y := by
        refine expect_congr rfl fun g _ => ?_
        exact Fintype.expect_equiv (MulAction.toPerm g) _ _ fun y => rfl
    _ = 𝔼 y, F y := Fintype.expect_const _

end MulAction

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The average of a function of the images of `k` distinct points under a random permutation is its
average over the injections of the `k` indices into the type. -/
theorem expect_embedding {k : ℕ} (e : Fin k ↪ α) (F : (Fin k ↪ α) → ℝ) :
    𝔼 ψ : Equiv.Perm α, F (e.trans ψ.toEmbedding) = 𝔼 g : Fin k ↪ α, F g := by
  have : MulAction.IsPretransitive (Equiv.Perm α) (Fin k ↪ α) :=
    Equiv.Perm.isMultiplyPretransitive α k
  rw [← MulAction.expect_smul (G := Equiv.Perm α) e F]
  refine expect_congr rfl fun ψ _ => ?_
  congr 1

/-- The average of a function of the images of two distinct points under a random permutation. -/
theorem expect_apply_apply {r s : α} (hrs : r ≠ s) (f : α → α → ℝ) :
    𝔼 ψ : Equiv.Perm α, f (ψ r) (ψ s) =
      (∑ p ∈ univ.offDiag, f p.1 p.2) / (Fintype.card α * (Fintype.card α - 1)) := by
  let e : Fin 2 ↪ α := ⟨![r, s], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  have h := expect_embedding e fun g => f (g 0) (g 1)
  have he : ∀ ψ : Equiv.Perm α, f ((e.trans ψ.toEmbedding) 0) ((e.trans ψ.toEmbedding) 1) =
      f (ψ r) (ψ s) := fun ψ => rfl
  simp only [he] at h
  rw [h, Fintype.expect_eq_sum_div_card, Fintype.card_embedding_eq, Fintype.card_fin]
  have hcard : ((Fintype.card α).descFactorial 2 : ℝ) = Fintype.card α * (Fintype.card α - 1) := by
    have h1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨r⟩
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, Nat.sub_zero,
      Nat.cast_sub h1]
    push_cast
    ring
  rw [hcard]
  congr 1
  refine sum_bij (fun g _ => (g 0, g 1)) ?_ ?_ ?_ ?_
  · intro g _
    simp
  · intro g _ g' _ h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨a, b⟩ hab
    simp only [mem_offDiag, mem_univ, true_and] at hab
    refine ⟨⟨![a, b], ?_⟩, mem_univ _, rfl⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro g _
    rfl

/-- The average, over a random permutation `ψ`, of a function of `ψ r`, `ψ s` and `ψ t` that changes
its sign when its last two arguments are exchanged is zero, for distinct points. -/
theorem expect_eq_zero_of_antisymm {r s t : α} (hrs : r ≠ s) (hrt : r ≠ t) (f : α → α → α → ℝ)
    (hf : ∀ a b c, f a c b = -f a b c) : 𝔼 ψ : Equiv.Perm α, f (ψ r) (ψ s) (ψ t) = 0 := by
  have h : 𝔼 ψ : Equiv.Perm α, f (ψ r) (ψ s) (ψ t) = 𝔼 ψ : Equiv.Perm α, -f (ψ r) (ψ s) (ψ t) := by
    refine Fintype.expect_equiv (Equiv.mulRight (swap s t)) _ _ fun ψ => ?_
    simp only [Equiv.coe_mulRight, coe_mul, Function.comp_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne hrs hrt]
    rw [hf (ψ r) (ψ s) (ψ t), neg_neg]
  rw [expect_neg_distrib] at h
  linarith

end Equiv.Perm
