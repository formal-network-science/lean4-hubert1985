module

public import Hubert1985.Basic.GroupTheory.PermExpect
public import NetworkScience.ForMathlib.Combinatorics.ClassCount

/-! # A random map with prescribed fibre sizes

For a random permutation `ψ` of the domain of a map `f` between finite types, the map `f ∘ ψ` is
uniform among the maps with the fibre sizes of `f` (`Equiv.Perm.expect_comp`). The number of these
maps, and that a permutation of the domain takes any of them to any other, are in
`NetworkScience.ForMathlib.Combinatorics.ClassCount`. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Equiv.Perm

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- For a random permutation `ψ`, the map `f ∘ ψ` is uniform among the maps with the fibre sizes
of `f`. -/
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
