module

public import FisherRaoMDP.Pinsker
public import FisherRaoMDP.WellPosedness

/-!
# Exponential convergence of the mirror descent flow

* `RegMDP.linear_convergence`: Theorem 2.8 of the paper for the mirror descent flow (2.10).
* `RegMDP.tendsto_V`: Remark 2.9 of the paper (pointwise convergence) for the same flow.

With `y(t) = ∫ KL(π^*_τ | π_t) dd^{π^*_τ}_ρ` and `δ(t) = V^{π_t}_τ(ρ) - V^*_τ(ρ)`, the proof rests on
the identity `y' = -(1 - γ) δ - τ y` (`RegMDP.IsMDFlow.hasDerivWithinAt_kl`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable {M : RegMDP S A} {κ : Kernel S A} [IsMarkovKernel κ] {I : Set ℝ} {Z : ℝ → Bb (S × A)}

/-! ### The divergence from a fixed policy -/

omit [IsMarkovKernel κ] in
lemma ac_policyB (hκ : M.MemPiMu κ) (Z : Bb (S × A)) (s : S) : κ s ≪ M.policyB Z s :=
  let ⟨_, h⟩ := hκ
  (h.absolutelyContinuous s).trans ((M.isGibbs_policyB Z).absolutelyContinuous' s)

/-- `KL(κ | 𝛑(Z + h)) = KL(κ | 𝛑(Z)) - ∫ h dκ + log ∫ exp h d𝛑(Z)`. -/
lemma toReal_klDiv_policyB_add (hκ : M.MemPiMu κ) (Z h : Bb (S × A)) (s : S) :
    (klDiv (κ s) (M.policyB (Z + h) s)).toReal = (klDiv (κ s) (M.policyB Z s)).toReal
      - ∫ a, h (s, a) ∂κ s + log (∫ a, exp (h (s, a)) ∂M.policyB Z s) := by
  have hZ := (klDiv_policy hκ (M.memPiMu_policyB Z)).1 s
  have hh := h.isBdd.section_right s
  rw [toReal_klDiv_of_measure_eq (ac_policyB hκ _ s) (by simp),
    toReal_klDiv_of_measure_eq (ac_policyB hκ _ s) (by simp), policyB_add]
  exact integral_llr_tilted_right (ac_policyB hκ _ s) (hh.integrable _)
    (integrable_exp_of_bdd hh.1 fun a ↦ h.abs_apply_le _) (klDiv_ne_top_iff.1 hZ).2

/-- The derivative of `Z ↦ ∫ KL(κ(· | s) | 𝛑(Z)(· | s)) ν(ds)` at `Z`:
`h ↦ ∫ (∫ h d𝛑(Z)(· | s) - ∫ h dκ(· | s)) ν(ds)`. -/
def dklB (M : RegMDP S A) (κ : Kernel S A) [IsMarkovKernel κ] (ν : Measure S)
    [IsProbabilityMeasure ν] (Z : Bb (S × A)) : Bb (S × A) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun h := ∫ s, (∫ a, h (s, a) ∂M.policyB Z s - ∫ a, h (s, a) ∂κ s) ∂ν
      map_add' h k := by
        rw [← integral_add
          (((h.isBdd.integral_kernel _).sub (h.isBdd.integral_kernel κ)).integrable ν)
          (((k.isBdd.integral_kernel _).sub (k.isBdd.integral_kernel κ)).integrable ν)]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        simp only [Bb.add_apply]
        rw [integral_add ((h.isBdd.section_right s).integrable _)
            ((k.isBdd.section_right s).integrable _),
          integral_add ((h.isBdd.section_right s).integrable _)
            ((k.isBdd.section_right s).integrable _)]
        ring
      map_smul' r h := by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        simp only [Bb.smul_apply]
        rw [integral_const_mul, integral_const_mul]
        ring }
    2 fun h ↦ abs_integral_le_of_bdd fun s ↦ by
      have h1 := abs_integral_le_of_bdd (μ := M.policyB Z s) (g := fun a ↦ h (s, a))
        fun a ↦ h.abs_apply_le _
      have h2 := abs_integral_le_of_bdd (μ := κ s) (g := fun a ↦ h (s, a))
        fun a ↦ h.abs_apply_le _
      exact (abs_sub _ _).trans (by linarith)

lemma dklB_apply (ν : Measure S) [IsProbabilityMeasure ν] (Z h : Bb (S × A)) :
    M.dklB κ ν Z h = ∫ s, (∫ a, h (s, a) ∂M.policyB Z s - ∫ a, h (s, a) ∂κ s) ∂ν := rfl

lemma hasFDerivAt_kl (hκ : M.MemPiMu κ) (ν : Measure S) [IsProbabilityMeasure ν]
    (Z : Bb (S × A)) : HasFDerivAt
      (fun Z ↦ ∫ s, (klDiv (κ s) (M.policyB Z s)).toReal ∂ν) (M.dklB κ ν Z) Z := by
  refine hasFDerivAt_of_sq (C := 20) fun h hh ↦ ?_
  have i := fun Z ↦ (klDiv_policy hκ (M.memPiMu_policyB Z)).2
  have ih := (h.isBdd.integral_kernel (M.policyB Z)).sub (h.isBdd.integral_kernel κ)
  rw [dklB_apply, ← integral_sub ((i _).integrable ν) ((i _).integrable ν),
    ← integral_sub (((i _).sub (i _)).integrable ν) (ih.integrable ν)]
  refine abs_integral_le_of_bdd fun s ↦ ?_
  have hm := (h.isBdd.section_right s).1
  have hδ : ∀ a, |h (s, a)| ≤ ‖h‖ := fun a ↦ h.abs_apply_le _
  have h1 := integral_le_log_integral_exp (ν := M.policyB Z s) hm hδ
  have h2 := log_integral_exp_sub_le_sq (ν := M.policyB Z s) hm hδ hh
  rw [toReal_klDiv_policyB_add hκ, abs_le]
  constructor <;> linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (sq_nonneg ‖h‖)]

/-- Along the mirror descent flow, `y(t) = ∫ KL(κ | π_t) dd^κ_ρ` satisfies
`y' = -(1 - γ) (V^{π_t}_τ(ρ) - V^κ_τ(ρ)) - τ y`, for every `κ ∈ Π_μ`. -/
lemma IsMDFlow.hasDerivWithinAt_kl (hZ : M.IsMDFlow I Z) (hκ : M.MemPiMu κ) (ρ : Measure S)
    [IsProbabilityMeasure ρ] {t : ℝ} (ht : t ∈ I) : HasDerivWithinAt
      (fun t ↦ ∫ s, (klDiv (κ s) (M.policyB (Z t) s)).toReal ∂M.occ κ ρ)
      (-(1 - M.γ) * (∫ s, M.V (M.policyB (Z t)) s ∂ρ - ∫ s, M.V κ s ∂ρ)
        - M.τ * ∫ s, (klDiv (κ s) (M.policyB (Z t) s)).toReal ∂M.occ κ ρ) I t := by
  refine ((hasFDerivAt_kl hκ (M.occ κ ρ) (Z t)).comp_hasDerivWithinAt t (hZ t ht)).congr_deriv ?_
  have hπ := M.memPiMu_policyB (Z t)
  have i1 := (isBdd_gap hκ hπ M.τ).integrable (M.occ κ ρ)
  have i2 := (klDiv_policy hκ hπ).2.integrable (M.occ κ ρ)
  have h1 := integral_gap hκ hπ ρ
  have h2 : M.dklB κ (M.occ κ ρ) (Z t) (M.mdField (Z t))
      = ∫ s, (M.gap M.τ κ (M.policyB (Z t)) s
          - M.τ * (klDiv (κ s) (M.policyB (Z t) s)).toReal) ∂M.occ κ ρ := by
    rw [dklB_apply]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have h3 : ∀ (m : Measure A) [IsProbabilityMeasure m], ∫ a, M.mdField (Z t) (s, a) ∂m
        = -(∫ a, M.gradB (Z t) (s, a) ∂m) - M.τ * log (∫ a, exp (Z t (s, a)) ∂M.μ) := fun m _ ↦ by
      have ig : Integrable (fun a ↦ -M.gradB (Z t) (s, a)) m :=
        (((M.gradB (Z t)).isBdd.section_right s).integrable m).neg
      simp only [mdField_eq]
      rw [integral_sub ig (integrable_const _), integral_neg]
      simp
    simp only [gap]
    rw [h3, h3, M.integral_gradB_self, M.integral_gradB _ hκ]
    ring
  rw [h2, integral_sub i1 (i2.const_mul _), h1, integral_const_mul]
  ring

/-! ### Measurability of the total variation distance -/

/-- For `κ ∈ Π_μ`, the function `s ↦ ‖𝛑(Z)(· | s) - κ(· | s)‖` is bounded and measurable, so that
its integrals have their usual meaning. -/
lemma isBdd_tvDist (hκ : M.MemPiMu κ) (Z : Bb (S × A)) :
    IsBdd fun s ↦ tvDist (M.policyB Z s) (κ s) := by
  obtain ⟨f, hf, h⟩ := id hκ
  let g : Bb (S × A) := Z - .mk f hf
  have hg : ∀ s, M.policyB Z s = (κ s).tilted fun a ↦ g (s, a) := fun s ↦ by
    have hκs : κ s = M.policyB (.mk f hf) s := h s
    rw [hκs, ← policyB_add, add_sub_cancel]
  have hN : IsBdd fun s ↦ ∫ a, exp (g (s, a)) ∂κ s := by
    refine IsBdd.integral_kernel (f := fun x ↦ exp (g x)) ⟨g.isBdd.1.exp, exp ‖g‖, fun x ↦ ?_⟩ κ
    rw [Real.abs_exp]; exact Real.exp_le_exp.2 (le_of_abs_le (g.abs_apply_le x))
  have key : ∀ s, tvDist (M.policyB Z s) (κ s)
      = ∫ a, |1 - exp (g (s, a)) / ∫ a, exp (g (s, a)) ∂κ s| ∂κ s := fun s ↦ by
    have hm := (g.isBdd.section_right s).1
    rw [tvDist_eq_integral_abs_rnDeriv_of_ac (hg s ▸ tilted_absolutelyContinuous _ _), hg s]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_tilted_left_self hm.aemeasurable] with a ha
    rw [ha, ENNReal.toReal_ofReal (by positivity)]
  have hmeas : Measurable fun x : S × A ↦ |1 - exp (g x) / ∫ a, exp (g (x.1, a)) ∂κ x.1| :=
    (measurable_const.sub (g.isBdd.1.exp.div (hN.1.comp measurable_fst))).abs
  have hKL := (klDiv_policy (M.memPiMu_policyB Z) hκ)
  obtain ⟨C, hC⟩ := hKL.2.2
  refine ⟨?_, √(2 * C), fun s ↦ ?_⟩
  · simp_rw [key]
    exact (hmeas.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  · rw [abs_of_nonneg tvDist_nonneg]
    refine Real.le_sqrt_of_sq_le ((tvDist_sq_le_klDiv (hKL.1 s)).trans ?_)
    linarith [le_of_abs_le (hC s)]

/-! ### The theorem -/

/-- Decay of the divergence and of the value function, relative to a policy `κ ∈ Π_μ`. -/
lemma IsMDFlow.decay (hZ : M.IsMDFlow (Ici 0) Z) (hκ : M.MemPiMu κ) (ρ : Measure S)
    [IsProbabilityMeasure ρ] {T : ℝ} (hT : 0 ≤ T) :
    exp (M.τ * T) * ∫ s, (klDiv (κ s) (M.policyB (Z T) s)).toReal ∂M.occ κ ρ
        + (1 - M.γ) * (∫ s, M.V (M.policyB (Z T)) s ∂ρ - ∫ s, M.V κ s ∂ρ)
          * ((exp (M.τ * T) - 1) / M.τ)
      ≤ ∫ s, (klDiv (κ s) (M.policyB (Z 0) s)).toReal ∂M.occ κ ρ := by
  have hτ := M.τ_pos
  set y : ℝ → ℝ := fun t ↦ ∫ s, (klDiv (κ s) (M.policyB (Z t) s)).toReal ∂M.occ κ ρ with hy
  set δ : ℝ → ℝ := fun t ↦ ∫ s, M.V (M.policyB (Z t)) s ∂ρ - ∫ s, M.V κ s ∂ρ with hδ
  have he : ∀ t, HasDerivAt (fun t ↦ exp (M.τ * t)) (exp (M.τ * t) * M.τ) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul M.τ).exp
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt
      (fun t ↦ exp (M.τ * t) * y t + (1 - M.γ) * δ T * ((exp (M.τ * t) - 1) / M.τ))
      (exp (M.τ * t) * (1 - M.γ) * (δ T - δ t)) (Icc 0 T) t := fun t ht ↦ by
    refine (((he t).hasDerivWithinAt.mul ((hZ.mono Icc_subset_Ici_self).hasDerivWithinAt_kl hκ ρ
      ht)).add ((((he t).hasDerivWithinAt.sub_const 1).div_const M.τ).const_mul
        ((1 - M.γ) * δ T))).congr_deriv ?_
    simp only [hδ]
    field_simp
    ring
  have hmono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
      have ht := interior_subset ht
      have h1 : δ T ≤ δ t := sub_le_sub_right (integral_mono
        ((isBdd_V (M.memPiMu_policyB _)).integrable _)
        ((isBdd_V (M.memPiMu_policyB _)).integrable _) fun s ↦
          hZ.antitoneOn_V (convex_Ici 0) s ht.1 hT ht.2) _
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le M.one_sub_γ_pos.le) (sub_nonpos.2 h1)
  simpa using hmono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT

/-- **Theorem 2.8**, for the mirror descent flow. Let `Z` solve (2.10) on `[0, ∞)`, let `π_t = 𝛑(Z_t)`
and let `π^*_τ(da | s) = exp (-(Q^*_τ(s, a) - V^*_τ(s)) / τ) μ(da)`. Then for all `ρ ∈ 𝒫(S)` and
`t > 0`,
* `V^{π_t}_τ(ρ) - V^*_τ(ρ) ≤ τ / ((1 - γ) (e^{τt} - 1)) ∫ KL(π^*_τ | π_0) dd^{π^*_τ}_ρ`;
* `∫ ‖π_t - π^*_τ‖² dd^{π^*_τ}_ρ ≤ 2 e^{-τt} ∫ KL(π^*_τ | π_0) dd^{π^*_τ}_ρ`, with the total variation
  norm. -/
theorem linear_convergence [MeasurableSpace.CountablyGenerated A] (hZ : M.IsMDFlow (Ici 0) Z)
    {κs : Kernel S A} [IsMarkovKernel κs]
    (hs : ∀ s, κs s = M.μ.withDensity fun a ↦
      ENNReal.ofReal (exp (-(M.Q M.optV (s, a) - M.optV s) / M.τ)))
    (ρ : Measure S) [IsProbabilityMeasure ρ] {t : ℝ} (ht : 0 < t) :
    ∫ s, M.V (M.policyB (Z t)) s ∂ρ - ∫ s, M.optV s ∂ρ
        ≤ M.τ / ((1 - M.γ) * (exp (M.τ * t) - 1))
          * ∫ s, (klDiv (κs s) (M.policyB (Z 0) s)).toReal ∂M.occ κs ρ ∧
      ∫ s, tvDist (M.policyB (Z t) s) (κs s) ^ 2 ∂M.occ κs ρ
        ≤ 2 * exp (-M.τ * t)
          * ∫ s, (klDiv (κs s) (M.policyB (Z 0) s)).toReal ∂M.occ κs ρ := by
  obtain ⟨hκs, hVs⟩ := optimal_spec hs
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  have h1 : 0 < exp (M.τ * t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
  have hπ := M.memPiMu_policyB (Z t)
  have hdec := hZ.decay hκs ρ ht.le
  rw [hVs] at hdec
  set y0 := ∫ s, (klDiv (κs s) (M.policyB (Z 0) s)).toReal ∂M.occ κs ρ
  set yt := ∫ s, (klDiv (κs s) (M.policyB (Z t) s)).toReal ∂M.occ κs ρ
  have hyt : 0 ≤ yt := integral_nonneg fun s ↦ ENNReal.toReal_nonneg
  have hδ : 0 ≤ ∫ s, M.V (M.policyB (Z t)) s ∂ρ - ∫ s, M.optV s ∂ρ :=
    sub_nonneg.2 (integral_mono (M.isBdd_optV.integrable _) ((isBdd_V hπ).integrable _)
      (optV_le_V hπ))
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h2 := (le_add_of_nonneg_left (by positivity)).trans hdec
    rw [mul_div_assoc', div_le_iff₀ hτ] at h2
    linarith
  · have h2 : exp (M.τ * t) * yt ≤ y0 := (le_add_of_nonneg_right (by positivity)).trans hdec
    have h3 : yt ≤ exp (-M.τ * t) * y0 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]; linarith
    calc ∫ s, tvDist (M.policyB (Z t) s) (κs s) ^ 2 ∂M.occ κs ρ
        ≤ ∫ s, 2 * (klDiv (κs s) (M.policyB (Z t) s)).toReal ∂M.occ κs ρ :=
          integral_mono_of_nonneg (.of_forall fun s ↦ sq_nonneg _)
            (((klDiv_policy hκs hπ).2.const_mul 2).integrable _) (.of_forall fun s ↦ by
              simp only
              rw [tvDist_comm]
              exact tvDist_sq_le_klDiv ((klDiv_policy hκs hπ).1 s))
      _ = 2 * yt := integral_const_mul _ _
      _ ≤ 2 * exp (-M.τ * t) * y0 := by linarith

open Filter in
lemma tendsto_div_exp_sub_one (K : ℝ) :
    Tendsto (fun t ↦ M.τ / ((1 - M.γ) * (exp (M.τ * t) - 1)) * K) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ (1 - M.γ) * (exp (M.τ * t) - 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop M.τ_pos))).const_mul_atTop M.one_sub_γ_pos
  simpa using (h1.const_div_atTop M.τ).mul_const K

open Filter in
/-- **Remark 2.9**, for the mirror descent flow: `V^{π_t}_τ(s) → V^*_τ(s)` as `t → ∞`, for every
`s ∈ S`. -/
theorem tendsto_V [MeasurableSpace.CountablyGenerated A] (hZ : M.IsMDFlow (Ici 0) Z) (s : S) :
    Tendsto (fun t ↦ M.V (M.policyB (Z t)) s) atTop (𝓝 (M.optV s)) := by
  obtain ⟨v, -, hopt, -, -, -, κs, hκs, hs, -⟩ := M.dpp
  have hv : M.optV = v := funext fun s ↦ by rw [optV, hopt, EReal.toReal_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_div_exp_sub_one (M := M) (∫ s, (klDiv (κs s)
      (M.policyB (Z 0) s)).toReal ∂M.occ κs (Measure.dirac s))).const_add (M.optV s))
    (.of_forall fun t ↦ optV_le_V (M.memPiMu_policyB _) s) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h := (linear_convergence hZ (hv ▸ hs) (Measure.dirac s) ht).1
  rw [integral_dirac' _ _ (isBdd_V (M.memPiMu_policyB _)).1.stronglyMeasurable,
    integral_dirac' _ _ M.isBdd_optV.1.stronglyMeasurable] at h
  linarith

end RegMDP

end FisherRaoMDP
