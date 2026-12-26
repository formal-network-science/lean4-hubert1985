module

public import Mathlib.Probability.UniformOn

/-! # Uniform choice from a finite set, with real probabilities

* `ProbabilityTheory.uniformOn_real_setOf`: the probability of a property is a proportion.
* `ProbabilityTheory.cond_uniformOn_real_setOf`: so is a conditional probability. -/

@[expose] public section

open Finset MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- For a uniform choice from `s`, the probability of `p` is the proportion of the elements of `s`
with the property `p`. -/
theorem uniformOn_real_setOf (s : Finset Ω) (p : Ω → Prop) [DecidablePred p] :
    (uniformOn (s : Set Ω)).real {x | p x} = #{x ∈ s | p x} / #s := by
  classical
  have h : (uniformOn (s : Set Ω)) {x | p x} =
      uniformOn (s : Set Ω) (↑({x ∈ s | p x} : Finset Ω)) := by
    rw [← uniformOn_inter_self s.finite_toSet]
    congr 1
    ext x; simp
  rw [measureReal_def, h, uniformOn_apply_finset, inter_eq_right.mpr (filter_subset _ _),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- For a uniform choice from `s`, the conditional probability of `p` given `q` is the proportion of
the elements with the property `p` among those with the property `q`. -/
theorem cond_uniformOn_real_setOf [Finite Ω] (s : Finset Ω) (p q : Ω → Prop) [DecidablePred p]
    [DecidablePred q] :
    ((uniformOn (s : Set Ω))[|{x | q x}]).real {x | p x} =
      #{x ∈ s | q x ∧ p x} / #{x ∈ s | q x} := by
  rw [measureReal_def, cond_apply (Set.toFinite _).measurableSet, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, uniformOn_real_setOf,
    show {x | q x} ∩ {x | p x} = {x | q x ∧ p x} from rfl, uniformOn_real_setOf]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [inv_div, div_mul_div_comm, mul_comm (#s : ℝ), mul_div_mul_right _ _ this]

end ProbabilityTheory
