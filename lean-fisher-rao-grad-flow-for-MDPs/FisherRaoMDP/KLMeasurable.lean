module

public import Mathlib

/-!
# Measurability of the Kullback–Leibler divergence along kernels

For finite kernels `κ, η` from `α` to a countably generated space `β`, the map
`a ↦ klDiv (κ a) (η a)` is measurable. (Not in Mathlib at the time of writing.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace FisherRaoMDP

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem measurable_klDiv_kernel [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a ↦ klDiv (κ a) (η a) := by
  classical
  have h : ∀ a, klDiv (κ a) (η a) = if κ a ≪ η a then
      ∫⁻ x, ENNReal.ofReal (klFun (κ.rnDeriv η a x).toReal) ∂η a else ∞ := fun a ↦ by
    rw [klDiv_eq_lintegral_klFun]
    split_ifs with hac
    · refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with x hx
      rw [hx]
    · rfl
  simp_rw [h]
  refine Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  refine Measurable.lintegral_kernel_prod_right' (κ := η)
    (f := fun p : α × β ↦ ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal)) ?_
  exact (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal

end FisherRaoMDP
