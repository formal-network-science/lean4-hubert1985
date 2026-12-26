module

public import Hubert1985.Basic.GroupTheory.PermExpect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Maps with prescribed fibre sizes

The maps `f : α → β` between finite types whose fibre over each `b` has `k b` elements.

* `Equiv.Perm.exists_comp_eq`: a permutation of `α` takes one such map to any other.
* `Equiv.Perm.expect_comp`: for a random permutation `ψ`, the map `f ∘ ψ` is uniform among the maps with
  the fibre sizes of `f`.
* `Fintype.exists_card_fiber_eq`: such a map exists when `∑ b, k b = |α|`.
* `Fintype.card_filter_card_fiber_mul_prod_factorial`: their number times `∏ b, (k b)!` is `|α|!`. -/

@[expose] public section

open Finset
open scoped BigOperators Nat

namespace Equiv.Perm

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] [Fintype β] in
/-- Two maps with the same fibre sizes differ by a permutation of their domain. -/
theorem exists_comp_eq {f g : α → β} (h : ∀ b, #{a | g a = b} = #{a | f a = b}) :
    ∃ σ : Equiv.Perm α, f ∘ σ = g := by
  have e : ∀ b, Nonempty ({a // g a = b} ≃ {a // f a = b}) := fun b => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact h b
  refine ⟨Equiv.ofFiberEquiv fun b => (e b).some, ?_⟩
  funext a
  exact Equiv.ofFiberEquiv_map _ a

omit [DecidableEq α] [Fintype β] in
/-- Composing with a permutation of the domain keeps the fibre sizes. -/
theorem card_filter_comp_eq (f : α → β) (σ : Equiv.Perm α) (b : β) :
    #{a | (f ∘ σ) a = b} = #{a | f a = b} :=
  card_equiv σ (by simp)

/-- For a random permutation `ψ`, the map `f ∘ ψ` is uniform among the maps with the fibre sizes of
`f`. -/
theorem expect_comp (f : α → β) (G : (α → β) → ℝ) :
    𝔼 ψ : Equiv.Perm α, G (f ∘ ψ) = 𝔼 g with ∀ b, #{a | g a = b} = #{a | f a = b}, G g := by
  set s : Finset (α → β) := {g | ∀ b, #{a | g a = b} = #{a | f a = b}} with hs
  have hconst : ∀ g ∈ s, 𝔼 ψ : Equiv.Perm α, G (g ∘ ψ) = 𝔼 ψ : Equiv.Perm α, G (f ∘ ψ) := by
    intro g hg
    obtain ⟨σ, rfl⟩ := exists_comp_eq (mem_filter.mp hg).2
    exact Fintype.expect_equiv (Equiv.mulLeft σ) _ _ fun ψ => rfl
  have hne : s.Nonempty := ⟨f, by simp [hs]⟩
  calc 𝔼 ψ : Equiv.Perm α, G (f ∘ ψ) = 𝔼 g ∈ s, 𝔼 ψ : Equiv.Perm α, G (g ∘ ψ) := by
        rw [expect_congr rfl hconst, expect_const hne]
    _ = 𝔼 ψ : Equiv.Perm α, 𝔼 g ∈ s, G (g ∘ ψ) := expect_comm _ _ _
    _ = 𝔼 _ψ : Equiv.Perm α, 𝔼 g ∈ s, G g := by
        refine expect_congr rfl fun ψ _ => ?_
        refine Finset.expect_equiv (ψ.symm.arrowCongr (Equiv.refl β)) ?_ ?_
        · intro g
          simp only [hs, mem_filter, mem_univ, true_and]
          have : (ψ.symm.arrowCongr (Equiv.refl β)) g = g ∘ ψ := by
            funext a; simp [Equiv.arrowCongr]
          rw [this]
          simp only [card_filter_comp_eq]
        · intro g _
          congr 1
    _ = 𝔼 g ∈ s, G g := Fintype.expect_const _

end Equiv.Perm

namespace Fintype

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] in
/-- Some map has fibres of the prescribed sizes, when these add up to the size of the domain. -/
theorem exists_card_fiber_eq (k : β → ℕ) (hk : ∑ b, k b = card α) :
    ∃ f : α → β, ∀ b, #{a | f a = b} = k b := by
  have e : α ≃ Σ b, Fin (k b) := Fintype.equivOfCardEq (by simp [hk])
  refine ⟨fun a => (e a).1, fun b => ?_⟩
  rw [Finset.card_equiv (t := {x : Σ b, Fin (k b) | x.1 = b}) e (by simp)]
  rw [show ({x : Σ b, Fin (k b) | x.1 = b} : Finset _) =
      univ.map (Function.Embedding.sigmaMk b) from ?_]
  · simp
  · ext ⟨c, x⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩; exact (congrArg Sigma.fst hy).symm

/-- The permutations that preserve a map `f` number `∏ b, |f⁻¹(b)|!`. -/
theorem card_filter_comp_eq (f : α → β) :
    #{ψ : Equiv.Perm α | f ∘ ψ = f} = ∏ b, (#{a | f a = b})! := by
  rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
  exact Finset.prod_congr rfl fun b _ => by rw [Fintype.card_subtype]

/-- The maps with fibres of the prescribed sizes `k b` number `|α|! / ∏ b, (k b)!`. -/
theorem card_filter_card_fiber_mul_prod_factorial (k : β → ℕ) (hk : ∑ b, k b = card α) :
    #{f : α → β | ∀ b, #{a | f a = b} = k b} * ∏ b, (k b)! = (card α)! := by
  obtain ⟨f, hf⟩ := exists_card_fiber_eq k hk
  rw [← Fintype.card_perm, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun ψ : Equiv.Perm α => f ∘ ψ)
      (t := {f : α → β | ∀ b, #{a | f a = b} = k b})]
  · rw [sum_const_nat (m := ∏ b, (k b)!)]
    intro g hg
    obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_comp_eq (f := f) (g := g)
      fun b => by rw [(mem_filter.mp hg).2 b, hf b]
    rw [← Finset.prod_congr rfl fun b _ => congrArg Nat.factorial (hf b), ← card_filter_comp_eq f]
    refine Finset.card_equiv (Equiv.mulRight σ⁻¹) fun ψ => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, Equiv.Perm.coe_mul]
    constructor
    · intro h
      rw [← Function.comp_assoc, h]
      funext a; simp
    · intro h
      funext a
      have := congrFun h (σ a)
      simpa using this
  · intro ψ _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro b
    rw [← hf b]
    exact Equiv.Perm.card_filter_comp_eq f ψ b

end Fintype
