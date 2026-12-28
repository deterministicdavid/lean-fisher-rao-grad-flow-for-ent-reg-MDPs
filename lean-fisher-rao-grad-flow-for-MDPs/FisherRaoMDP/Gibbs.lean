module

public import Mathlib

/-!
# The Gibbs variational principle for bounded functions

For a probability measure `μ`, a bounded measurable `q` and `τ > 0`,
`inf_m (∫ q dm + τ KL(m | μ)) = -τ log ∫ exp (-q / τ) dμ`,
the infimum being over all probability measures `m`, and it is attained only at the tilted measure
`dm ∝ exp (-q / τ) dμ`. This is Proposition 1.4.2 of Dupuis and Ellis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace FisherRaoMDP

variable {α : Type*} [MeasurableSpace α] {μ m : Measure α} {g q : α → ℝ} {C τ : ℝ}

lemma integrable_of_bdd [IsFiniteMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  .of_bound hg.aestronglyMeasurable C (.of_forall hC)

lemma integrable_exp_of_bdd [IsFiniteMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ exp (g x)) μ :=
  .of_bound (by fun_prop) (exp C) (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_exp]; exact exp_le_exp.2 (le_of_abs_le (hC x)))

lemma abs_integral_le_of_bdd [IsProbabilityMeasure μ] (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := g) (.of_forall hC)

lemma integral_exp_mem_Icc [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    ∫ x, exp (g x) ∂μ ∈ Set.Icc (exp (-C)) (exp C) := by
  have hi := integrable_exp_of_bdd (μ := μ) hg hC
  constructor
  · simpa using integral_mono (integrable_const (exp (-C))) hi
      fun x ↦ exp_le_exp.2 (neg_le_of_abs_le (hC x))
  · simpa using integral_mono hi (integrable_const (exp C))
      fun x ↦ exp_le_exp.2 (le_of_abs_le (hC x))

lemma integral_exp_pos_of_bdd [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    0 < ∫ x, exp (g x) ∂μ :=
  (exp_pos _).trans_le (integral_exp_mem_Icc hg hC).1

lemma abs_log_integral_exp_le [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    |log (∫ x, exp (g x) ∂μ)| ≤ C := by
  have h := integral_exp_mem_Icc (μ := μ) hg hC
  have hpos := integral_exp_pos_of_bdd (μ := μ) hg hC
  exact abs_le.2 ⟨(le_log_iff_exp_le hpos).2 h.1, (log_le_iff_le_exp hpos).2 h.2⟩

/-! ### The tilted measure -/

lemma llr_tilted_ae [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    llr (μ.tilted g) μ =ᵐ[μ.tilted g] fun x ↦ g x - log (∫ x, exp (g x) ∂μ) :=
  (tilted_absolutelyContinuous μ g).ae_le
    (log_rnDeriv_tilted_left_self (integrable_exp_of_bdd hg hC))

lemma integral_llr_tilted [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    ∫ x, llr (μ.tilted g) μ x ∂(μ.tilted g)
      = ∫ x, g x ∂(μ.tilted g) - log (∫ x, exp (g x) ∂μ) := by
  have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := μ) hg hC)
  rw [integral_congr_ae (llr_tilted_ae hg hC),
    integral_sub (integrable_of_bdd hg hC) (integrable_const _)]
  simp

lemma integrable_llr_tilted [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    Integrable (llr (μ.tilted g) μ) (μ.tilted g) := by
  have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := μ) hg hC)
  exact ((integrable_of_bdd hg hC).sub (integrable_const _)).congr (llr_tilted_ae hg hC).symm

lemma klDiv_tilted_ne_top [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    klDiv (μ.tilted g) μ ≠ ∞ :=
  klDiv_ne_top (tilted_absolutelyContinuous μ g) (integrable_llr_tilted hg hC)

lemma toReal_klDiv_tilted [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    (klDiv (μ.tilted g) μ).toReal = ∫ x, llr (μ.tilted g) μ x ∂(μ.tilted g) := by
  have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := μ) hg hC)
  exact toReal_klDiv_of_measure_eq (tilted_absolutelyContinuous μ g) (by simp)

lemma toReal_klDiv_tilted_le [IsProbabilityMeasure μ] (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    (klDiv (μ.tilted g) μ).toReal ≤ 2 * C := by
  have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := μ) hg hC)
  rw [toReal_klDiv_tilted hg hC, integral_llr_tilted hg hC]
  have h1 := abs_le.1 (abs_integral_le_of_bdd (μ := μ.tilted g) hC)
  have h2 := abs_le.1 (abs_log_integral_exp_le (μ := μ) hg hC)
  linarith [h1.2, h2.1]

/-! ### The variational principle -/

/-- `-τ log ∫ exp (-q / τ) dμ`, the value of the entropy-regularised minimisation problem. -/
noncomputable def softmin (τ : ℝ) (μ : Measure α) (q : α → ℝ) : ℝ :=
  -τ * log (∫ x, exp (-τ⁻¹ * q x) ∂μ)

/-- The entropy-regularised objective `∫ q dm + τ KL(m | μ)`, with values in `(-∞, ∞]`. -/
noncomputable def regObj (τ : ℝ) (μ : Measure α) (q : α → ℝ) (m : Measure α) : EReal :=
  ((∫ x, q x ∂m : ℝ) : EReal) + ((ENNReal.ofReal τ * klDiv m μ : ℝ≥0∞) : EReal)

omit [MeasurableSpace α] in
lemma bdd_scale (hC : ∀ x, |q x| ≤ C) (x : α) : |(-τ⁻¹ * q x)| ≤ |τ⁻¹| * C := by
  rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

/-- When the KL term is finite, the objective exceeds `softmin` by `τ` times the divergence from
the tilted measure. -/
theorem integral_add_klDiv_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hτ : 0 < τ)
    (hq : Measurable q) (hC : ∀ x, |q x| ≤ C) (h : klDiv m μ ≠ ∞) :
    ∫ x, q x ∂m + τ * (klDiv m μ).toReal
      = softmin τ μ q + τ * (klDiv m (μ.tilted fun x ↦ -τ⁻¹ * q x)).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  have hg : Measurable fun x ↦ -τ⁻¹ * q x := by fun_prop
  have he := integrable_exp_of_bdd (μ := μ) hg (bdd_scale hC)
  have := isProbabilityMeasure_tilted he
  rw [softmin, toReal_klDiv_of_measure_eq hac (measure_univ.trans measure_univ.symm),
    toReal_klDiv_of_measure_eq (hac.trans (absolutelyContinuous_tilted he))
      (measure_univ.trans measure_univ.symm),
    integral_llr_tilted_right hac (integrable_of_bdd hg (bdd_scale hC)) he hint,
    integral_const_mul]
  field_simp
  ring

lemma regObj_of_ne_top (hτ : 0 < τ) (h : klDiv m μ ≠ ∞) :
    regObj τ μ q m = ((∫ x, q x ∂m + τ * (klDiv m μ).toReal : ℝ) : EReal) := by
  rw [regObj, ← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul hτ.le, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg, EReal.coe_add]

lemma regObj_of_eq_top (hτ : 0 < τ) (h : klDiv m μ = ∞) : regObj τ μ q m = ⊤ := by
  rw [regObj, h, ENNReal.mul_top (by simpa using hτ), EReal.coe_ennreal_top, EReal.coe_add_top]

/-- The objective depends on `q` only through its `μ`-a.e. class. -/
lemma regObj_congr {q' : α → ℝ} (hτ : 0 < τ) (h : q =ᵐ[μ] q') :
    regObj τ μ q m = regObj τ μ q' m := by
  by_cases hm : m ≪ μ
  · rw [regObj, regObj, integral_congr_ae (hm.ae_eq h)]
  · rw [regObj_of_eq_top hτ (klDiv_of_not_ac hm), regObj_of_eq_top hτ (klDiv_of_not_ac hm)]

theorem softmin_le_regObj [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hτ : 0 < τ)
    (hq : Measurable q) (hC : ∀ x, |q x| ≤ C) : (softmin τ μ q : EReal) ≤ regObj τ μ q m := by
  by_cases h : klDiv m μ = ∞
  · simp [regObj_of_eq_top hτ h]
  · rw [regObj_of_ne_top hτ h, integral_add_klDiv_eq hτ hq hC h]
    exact_mod_cast le_add_of_nonneg_right (by positivity)

/-- The tilted measure attains the infimum (real-valued form). -/
theorem integral_tilted_add_klDiv [IsProbabilityMeasure μ] (hτ : 0 < τ) (hq : Measurable q)
    (hC : ∀ x, |q x| ≤ C) :
    ∫ x, q x ∂(μ.tilted fun x ↦ -τ⁻¹ * q x)
      + τ * (klDiv (μ.tilted fun x ↦ -τ⁻¹ * q x) μ).toReal = softmin τ μ q := by
  have hg : Measurable fun x ↦ -τ⁻¹ * q x := by fun_prop
  have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := μ) hg (bdd_scale hC))
  rw [integral_add_klDiv_eq hτ hq hC (klDiv_tilted_ne_top hg (bdd_scale hC)), klDiv_self]
  simp

/-- The tilted measure is the only minimiser. -/
theorem regObj_eq_softmin_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hτ : 0 < τ)
    (hq : Measurable q) (hC : ∀ x, |q x| ≤ C) :
    regObj τ μ q m = softmin τ μ q ↔ m = μ.tilted fun x ↦ -τ⁻¹ * q x := by
  have hg : Measurable fun x ↦ -τ⁻¹ * q x := by fun_prop
  have he := integrable_exp_of_bdd (μ := μ) hg (bdd_scale hC)
  have := isProbabilityMeasure_tilted he
  constructor
  · intro h
    have hfin : klDiv m μ ≠ ∞ := fun h' ↦ by simp [regObj_of_eq_top hτ h'] at h
    obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hfin
    have hfin' : klDiv m (μ.tilted fun x ↦ -τ⁻¹ * q x) ≠ ∞ :=
      klDiv_ne_top (hac.trans (absolutelyContinuous_tilted he))
        (integrable_llr_tilted_right hac (integrable_of_bdd hg (bdd_scale hC)) hint he)
    rw [regObj_of_ne_top hτ hfin, integral_add_klDiv_eq hτ hq hC hfin, EReal.coe_eq_coe_iff,
      add_eq_left, mul_eq_zero, ENNReal.toReal_eq_zero_iff] at h
    exact klDiv_eq_zero_iff.1 ((h.resolve_left hτ.ne').resolve_right hfin')
  · rintro rfl
    rw [regObj_of_ne_top hτ (klDiv_tilted_ne_top hg (bdd_scale hC)),
      integral_tilted_add_klDiv hτ hq hC]

/-- **Gibbs variational principle.** -/
theorem softmin_eq_iInf [IsProbabilityMeasure μ] (hτ : 0 < τ) (hq : Measurable q)
    (hC : ∀ x, |q x| ≤ C) :
    (softmin τ μ q : EReal) = ⨅ m : ProbabilityMeasure α, regObj τ μ q m := by
  have hg : Measurable fun x ↦ -τ⁻¹ * q x := by fun_prop
  have hp := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := μ) hg (bdd_scale hC))
  refine le_antisymm (le_iInf fun m ↦ softmin_le_regObj hτ hq hC) ?_
  exact iInf_le_of_le ⟨_, hp⟩ (le_of_eq
    ((regObj_eq_softmin_iff (m := μ.tilted fun x ↦ -τ⁻¹ * q x) hτ hq hC).2 rfl))

end FisherRaoMDP
