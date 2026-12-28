module

public import FisherRaoMDP.FisherRaoFlow

/-!
# Lipschitz dependence of policies and occupancy measures

* `RegMDP.norm_kerDens_sub_le`: `sup_s ‖𝛑(Z)(· | s) - 𝛑(Z')(· | s)‖ ≤ 2 ‖Z - Z'‖`.
* `RegMDP.abs_integral_occ_sub_le`: for `π, π' ∈ Π_μ` and `W ∈ B_b(S)`,
  `|∫ W dd^π_ρ - ∫ W dd^π'_ρ| ≤ γ / (1 - γ) ‖W‖ sup_s ‖π(· | s) - π'(· | s)‖`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set

noncomputable section

namespace FisherRaoMDP.RegMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {M : RegMDP S A}
  {Z Z' : Bb (S × A)}

lemma norm_dkerDens_le (Z : Bb (S × A)) : ‖M.dkerDens Z‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

/-- `Z ↦ 𝛑(Z)` is Lipschitz. -/
lemma norm_kerDens_sub_le (Z Z' : Bb (S × A)) :
    ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ ≤ 2 * ‖Z - Z'‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun Z ↦ M.kerDens (M.policyB Z))
    (fun Z _ ↦ (hasFDerivAt_kerDens (M := M) Z).hasFDerivWithinAt)
    (fun Z _ ↦ norm_dkerDens_le Z) (mem_univ Z') (mem_univ Z)

/-- **Lipschitz dependence of the occupancy measure on the policy**. -/
lemma abs_integral_occ_sub_le (Z Z' : Bb (S × A)) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {W : S → ℝ} {C : ℝ} (hW : Measurable W) (hC : ∀ s, |W s| ≤ C) :
    |∫ s, W s ∂M.occ (M.policyB Z) ρ - ∫ s, W s ∂M.occ (M.policyB Z') ρ|
      ≤ M.γ / (1 - M.γ) * C * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := by
  have hγ := M.one_sub_γ_pos
  have hWb : IsBdd W := ⟨hW, C, hC⟩
  -- `U = W + γ P_π' U`, and hence `U = F + γ P_π U`
  obtain ⟨hU, hfix⟩ := resolvent_spec (M := M) (M.policyB Z') hWb
  set U : S → ℝ := fun s ↦ 1 / (1 - M.γ) * ∫ s', W s' ∂M.occ (M.policyB Z') (Measure.dirac s)
  have hfix' : ∀ s, U s = W s + M.γ * ∫ s', U s' ∂M.stateKernel (M.policyB Z') s := hfix
  have hUC : ∀ s, |U s| ≤ 1 / (1 - M.γ) * C := fun s ↦ by
    simp only [U]
    rw [abs_mul, abs_of_pos (one_div_pos.2 hγ)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd hC) (one_div_pos.2 hγ).le
  set D : S → ℝ := fun s ↦ ∫ s', U s' ∂M.stateKernel (M.policyB Z') s
    - ∫ s', U s' ∂M.stateKernel (M.policyB Z) s
  have hU2 : IsBdd fun x : S × S ↦ U x.2 := hU.comp measurable_snd
  have hD : IsBdd D := (hU2.integral_kernel (M.stateKernel (M.policyB Z'))).sub
    (hU2.integral_kernel (M.stateKernel (M.policyB Z)))
  have e1 := M.resolvent (κ := M.policyB Z') ρ hU hWb hfix'
  have e2 := M.resolvent (κ := M.policyB Z) ρ hU (hWb.add (hD.const_mul M.γ)) fun s ↦ by
    rw [hfix' s]; simp only [D]; ring
  rw [integral_add (hWb.integrable _) ((hD.const_mul _).integrable _), integral_const_mul M.γ] at e2
  have e3 : ∫ s, W s ∂M.occ (M.policyB Z) ρ - ∫ s, W s ∂M.occ (M.policyB Z') ρ
      = -(M.γ * ∫ s, D s ∂M.occ (M.policyB Z) ρ) := by linarith
  have hDb : ∀ s, |D s| ≤ 1 / (1 - M.γ) * C
      * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := fun s ↦ by
    simp only [D]
    rw [M.integral_stateKernel hU, M.integral_stateKernel hU, abs_sub_comm]
    exact abs_integral_policyB_sub_le
      (((hU.comp (measurable_snd (α := S × A))).integral_kernel M.P).section_right s)
      (fun a ↦ abs_integral_le_of_bdd hUC) s
  rw [e3, abs_neg, abs_mul, abs_of_nonneg M.γ_nonneg]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd hDb) M.γ_nonneg).trans_eq ?_
  ring

end FisherRaoMDP.RegMDP
