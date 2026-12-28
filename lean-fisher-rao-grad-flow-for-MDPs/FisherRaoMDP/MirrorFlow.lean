module

public import FisherRaoMDP.Differentiability

/-!
# The mirror descent flow

* `RegMDP.IsMDFlow`: solutions `Z` of the mirror descent flow (2.10) in `B_b(S × A)`.
* `RegMDP.value_monotone`: Proposition 2.6 of the paper. Along the flow, `t ↦ V^{π_t}_τ` is
  differentiable in `B_b(S)`, with
  `∂_t V^{π_t}_τ(s) = -(1 - γ)⁻¹ ∫∫ (δV^{π_t}_τ/δπ)² dπ_t dd^{π_t}(· | s) ≤ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable (M : RegMDP S A)

/-- The right-hand side `-(Q^{𝛑(Z)}_τ + τ Z - V^{𝛑(Z)}_τ)` of the mirror descent flow (2.10), as an
element of `B_b(S × A)`. -/
def mdField (Z : Bb (S × A)) : Bb (S × A) :=
  .mk (fun x ↦ -(M.Q (M.V (M.policyB Z)) x + M.τ * Z x - M.V (M.policyB Z) x.1)) (by
    have hV := isBdd_V (M.memPiMu_policyB Z)
    simpa using (((isBdd_Q hV).add (Z.isBdd.const_mul M.τ)).sub
      (hV.comp measurable_fst)).const_mul (-1))

lemma mdField_apply (Z : Bb (S × A)) (x : S × A) :
    M.mdField Z x = -(M.Q (M.valueB Z) x + M.τ * Z x - M.valueB Z x.1) := rfl

/-- `Z` solves the mirror descent flow (2.10) on `I ⊆ ℝ`:
`∂_t Z_t = -(Q^{π_t}_τ + τ Z_t - V^{π_t}_τ)` with `π_t = 𝛑(Z_t)`, for all `t ∈ I`, where the
derivative is taken in `B_b(S × A)` and is one-sided at the end points of `I`. Such a `Z` is
automatically of class `C¹`, see `IsMDFlow.contDiffOn`. -/
def IsMDFlow (I : Set ℝ) (Z : ℝ → Bb (S × A)) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt Z (M.mdField (Z t)) I t

variable {M} {I : Set ℝ} {Z : ℝ → Bb (S × A)}

lemma mdField_eq (Z : Bb (S × A)) (x : S × A) :
    M.mdField Z x = -M.gradB Z x - M.τ * log (∫ a, exp (Z (x.1, a)) ∂M.μ) := by
  rw [mdField_apply, gradB_apply]; ring

lemma norm_mdField_sub_le (Z Z' : Bb (S × A)) :
    ‖M.mdField Z - M.mdField Z'‖ ≤ 2 * ‖M.valueB Z - M.valueB Z'‖ + M.τ * ‖Z - Z'‖ := by
  have hτ := M.τ_pos
  refine Bb.norm_le (by positivity) fun x ↦ ?_
  have h1 := abs_Q_sub_le (M := M) (M.valueB Z).isBdd (M.valueB Z').isBdd
    (fun s ↦ (M.valueB Z - M.valueB Z').abs_apply_le s) x
  have h2 := (M.valueB Z - M.valueB Z').abs_apply_le x.1
  have h3 := mul_le_mul_of_nonneg_left ((Z - Z').abs_apply_le x) hτ.le
  have h4 := mul_le_mul_of_nonneg_right M.γ_lt_one.le (norm_nonneg (M.valueB Z - M.valueB Z'))
  have h5 : |M.τ * (Z x - Z' x)| ≤ M.τ * ‖Z - Z'‖ := by rwa [abs_mul, abs_of_pos hτ]
  simp only [Bb.sub_apply, mdField_apply] at h2 ⊢
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]

lemma continuous_valueB : Continuous M.valueB :=
  continuous_iff_continuousAt.2 fun Z ↦ (M.hasFDerivAt_valueB Z).continuousAt

lemma continuous_mdField : Continuous M.mdField := by
  refine continuous_iff_continuousAt.2 fun Z ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun Z' ↦ norm_mdField_sub_le Z' Z) ?_
  have : Continuous fun Z' ↦ 2 * ‖M.valueB Z' - M.valueB Z‖ + M.τ * ‖Z' - Z‖ := by
    have := continuous_valueB (M := M); fun_prop
  simpa using this.tendsto Z

namespace IsMDFlow

lemma mono {J : Set ℝ} (hZ : M.IsMDFlow I Z) (hJ : J ⊆ I) : M.IsMDFlow J Z :=
  fun t ht ↦ (hZ t (hJ ht)).mono hJ

lemma continuousOn (hZ : M.IsMDFlow I Z) : ContinuousOn Z I :=
  fun t ht ↦ (hZ t ht).continuousWithinAt

/-- Solutions of (2.10) are of class `C¹`. -/
lemma contDiffOn (hZ : M.IsMDFlow I Z) (hI : UniqueDiffOn ℝ I) : ContDiffOn ℝ 1 Z I := by
  refine (contDiffOn_one_iff_derivWithin hI).2 ⟨fun t ht ↦ (hZ t ht).differentiableWithinAt, ?_⟩
  exact (continuous_mdField.comp_continuousOn hZ.continuousOn).congr fun t ht ↦
    (hZ t ht).derivWithin (hI t ht)

end IsMDFlow

/-- The derivative of the value function in the direction of the flow. -/
lemma dvalueB_mdField (Z : Bb (S × A)) (s : S) : M.dvalueB Z (M.mdField Z) s
    = -(1 / (1 - M.γ)) * ∫ s', ∫ a, M.flatDeriv (M.policyB Z) (s', a) ^ 2
        ∂M.policyB Z s' ∂M.occ (M.policyB Z) (Measure.dirac s) := by
  rw [dvalueB_apply, neg_mul, ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (.of_forall fun s' ↦ ?_)
  have h1 : ∫ a, M.flatDeriv (M.policyB Z) (s', a) ^ 2 ∂M.policyB Z s'
      = ∫ a, M.gradB Z (s', a) * M.gradB Z (s', a) ∂M.policyB Z s' := by
    refine integral_congr_ae ?_
    filter_upwards [M.gradB_ae Z s'] with a ha
    rw [ha, sq]
  have i1 := ((isBdd_mul (M.gradB Z) (M.gradB Z)).section_right s').integrable (M.policyB Z s')
  have i1' : Integrable (fun a ↦ -(M.gradB Z (s', a) * M.gradB Z (s', a))) (M.policyB Z s') :=
    i1.neg
  have i2 := ((M.gradB Z).isBdd.section_right s').integrable (M.policyB Z s')
  simp only
  rw [h1, ← integral_neg]
  calc ∫ a, M.gradB Z (s', a) * M.mdField Z (s', a) ∂M.policyB Z s'
      = ∫ a, (-(M.gradB Z (s', a) * M.gradB Z (s', a))
          - M.τ * log (∫ a, exp (Z (s', a)) ∂M.μ) * M.gradB Z (s', a)) ∂M.policyB Z s' :=
        integral_congr_ae (.of_forall fun a ↦ by simp only [mdField_eq]; ring)
    _ = ∫ a, -(M.gradB Z (s', a) * M.gradB Z (s', a)) ∂M.policyB Z s' := by
        rw [integral_sub i1' (i2.const_mul _), integral_const_mul, M.integral_gradB_self,
          mul_zero, sub_zero]

/-- **Proposition 2.6.** Let `Z` solve the mirror descent flow (2.10) on `[0, T)` and let
`π_t = 𝛑(Z_t)`. Then `t ↦ V^{π_t}_τ ∈ B_b(S)` is differentiable on `[0, T)`, and for all `s ∈ S`,
`∂_t V^{π_t}_τ(s) = -(1 - γ)⁻¹ ∫∫ (δV^{π_t}_τ/δπ (s', a))² π_t(da | s') d^{π_t}(ds' | s) ≤ 0`. -/
theorem value_monotone {T : ℝ} (hZ : M.IsMDFlow (Ico 0 T) Z) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ D : Bb S, HasDerivWithinAt (fun r ↦ M.valueB (Z r)) D (Ico 0 T) t ∧
      (∀ s, D s = -(1 / (1 - M.γ)) * ∫ s', ∫ a, M.flatDeriv (M.policyB (Z t)) (s', a) ^ 2
        ∂M.policyB (Z t) s' ∂M.occ (M.policyB (Z t)) (Measure.dirac s)) ∧ ∀ s, D s ≤ 0 := by
  refine ⟨_, (M.hasFDerivAt_valueB (Z t)).comp_hasDerivWithinAt t (hZ t ht),
    dvalueB_mdField (Z t), fun s ↦ ?_⟩
  rw [dvalueB_mdField, neg_mul]
  exact neg_nonpos.2 (mul_nonneg (one_div_nonneg.2 M.one_sub_γ_pos.le)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- The value function decreases along the flow, on any interval. -/
lemma IsMDFlow.antitoneOn_V (hZ : M.IsMDFlow I Z) (hI : Convex ℝ I) (s : S) :
    AntitoneOn (fun t ↦ M.V (M.policyB (Z t)) s) I := by
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun t ↦ M.V (M.policyB (Z t)) s)
      (M.dvalueB (Z t) (M.mdField (Z t)) s) I t := fun t ht ↦
    (Bb.evalCLM s).hasFDerivAt.comp_hasDerivWithinAt t
      ((M.hasFDerivAt_valueB (Z t)).comp_hasDerivWithinAt t (hZ t ht))
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t _ ↦ ?_
  rw [dvalueB_mdField, neg_mul]
  exact neg_nonpos.2 (mul_nonneg (one_div_nonneg.2 M.one_sub_γ_pos.le)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

end RegMDP

end FisherRaoMDP
