module

public import FisherRaoMDP.FisherRaoFlow

/-!
# Bounded log-densities along approximate Fisher–Rao flows

* `ae_le_of_setIntegral_deriv_nonpos`: a maximum principle for differentiable curves in `L¹(μ)`.
* `RegMDP.abs_log_density_le`: if
  `∂_t π_t = -(q_t + τ ln (dπ_t/dμ) - ∫ (q_t + τ ln (dπ_t/dμ)) dπ_t) π_t` on `(0, T]` in the norm `sup_s ‖·‖` and `‖q_t‖ ≤ B`, then
  `|ln (dπ_t/dμ)| ≤ ‖ln (dπ_0/dμ)‖ + 2 B t`.
* `RegMDP.IsApproxFRFlow`: solutions of the approximate Fisher–Rao flow (2.11).
* `RegMDP.IsApproxFRFlow.exists_bound`: the resulting uniform bound along such a solution.

No regularity of `t ↦ q_t` is assumed. The entropy term `τ ln (dπ_t/dμ)` does not contribute to the
bound, because on superlevel sets of the density it is on average at least as large as its mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {f' : E} {a b t : ℝ} (h : HasDerivWithinAt f f' (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

section MaximumPrinciple

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- `∫ (f - k)⁺ dμ`. -/
def excess (μ : Measure α) (k : ℝ) (f : Lp ℝ 1 μ) : ℝ := ∫ a, max (f a - k) 0 ∂μ

lemma integrable_excess (k : ℝ) (f : Lp ℝ 1 μ) : Integrable (fun a ↦ max (f a - k) 0) μ :=
  ((L1.integrable_coeFn f).sub (integrable_const k)).pos_part

lemma continuous_excess (k : ℝ) : Continuous (excess μ k) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, L1.norm_eq_integral_norm, excess, excess,
    ← integral_sub (integrable_excess k f) (integrable_excess k g)]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((integrable_excess k f).sub (integrable_excess k g)).abs (L1.integrable_coeFn _).norm ?_)
  filter_upwards [Lp.coeFn_sub f g] with a ha
  rw [ha, Pi.sub_apply, Real.norm_eq_abs]
  simpa using abs_max_sub_max_le_abs (f a - k) (g a - k) 0

/-- `f ↦ ∫_E f dμ` on `L¹(μ)`. -/
def setIntegralCLM (μ : Measure α) (E : Set α) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun f := ∫ a in E, f a ∂μ
      map_add' f g := by
        rw [← integral_add (L1.integrable_coeFn _).integrableOn
          (L1.integrable_coeFn _).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add _ _))
      map_smul' r f := by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul _ _)) }
    1 fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
        (L1.integrable_coeFn _).norm (.of_forall fun _ ↦ norm_nonneg _))

omit [IsProbabilityMeasure μ] in
lemma setIntegralCLM_apply (E : Set α) (f : Lp ℝ 1 μ) :
    setIntegralCLM μ E f = ∫ a in E, f a ∂μ := rfl

lemma le_excess (k : ℝ) (f : Lp ℝ 1 μ) (E : Set α) :
    setIntegralCLM μ E f - μ.real E * k ≤ excess μ k f := by
  have h1 := (L1.integrable_coeFn f).integrableOn (s := E)
  rw [setIntegralCLM_apply, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub h1 (integrable_const _)]
  refine (integral_mono (h1.sub (integrable_const _)) (integrable_excess k f).integrableOn
    fun a ↦ le_max_left _ _).trans ?_
  exact setIntegral_le_integral (integrable_excess k f) (.of_forall fun _ ↦ le_max_right _ _)

lemma excess_eq (k : ℝ) (f : Lp ℝ 1 μ) {g : α → ℝ} (hg : Measurable g) (hf : f =ᵐ[μ] g) :
    excess μ k f = setIntegralCLM μ {a | k < g a} f - μ.real {a | k < g a} * k := by
  have h1 := (L1.integrable_coeFn f).integrableOn (s := {a | k < g a})
  rw [setIntegralCLM_apply, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub h1 (integrable_const _), ← integral_indicator (measurableSet_lt measurable_const hg), excess]
  refine integral_congr_ae ?_
  filter_upwards [hf] with a ha
  by_cases h : k < g a
  · rw [indicator_of_mem (by exact h), max_eq_left (by rw [ha]; linarith)]
  · rw [indicator_of_notMem (by exact h), max_eq_right (by rw [ha]; linarith)]

/-- **Maximum principle.** Let `t ↦ f t` be continuous on `[0, T]` and differentiable on `(0, T]` in
`L¹(μ)`, with derivative `f' t`. If `f 0 ≤ k` and `∫_{f t > k} f' t dμ ≤ 0` for all `t`, then
`f t ≤ k` for all `t`. -/
lemma ae_le_of_setIntegral_deriv_nonpos {T k : ℝ} {y y' : ℝ → Lp ℝ 1 μ} {f f' : ℝ → α → ℝ}
    (hc : ContinuousOn y (Icc 0 T)) (hy : ∀ t ∈ Ioc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hm : ∀ t ∈ Icc 0 T, Measurable (f t)) (hf : ∀ t ∈ Icc 0 T, y t =ᵐ[μ] f t)
    (hf' : ∀ t ∈ Ioc 0 T, y' t =ᵐ[μ] f' t) (h0 : ∀ᵐ a ∂μ, f 0 a ≤ k)
    (h : ∀ t ∈ Ioc 0 T, ∫ a in {a | k < f t a}, f' t a ∂μ ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ a ∂μ, f t a ≤ k := by
  have hsub : ∀ z ∈ Icc 0 t, t - z ∈ Icc 0 T := fun z hz ↦
    ⟨by linarith [hz.2], by linarith [hz.1, ht.2]⟩
  have key : ∀ ε > 0, excess μ k (y t) ≤ ε * t := fun ε hε ↦ by
    have h1 := image_le_of_liminf_slope_right_lt_deriv_boundary' (a := 0) (b := t)
      (f := fun z ↦ -excess μ k (y (t - z))) (f' := fun _ ↦ 0)
      (B := fun z ↦ -excess μ k (y t) + ε * z) (B' := fun _ ↦ ε)
      (((continuous_excess k).comp_continuousOn (hc.comp (by fun_prop) hsub)).neg) ?_ (by simp)
      (by fun_prop) (fun z _ ↦ by
        simpa using (((hasDerivAt_id z).const_mul ε).const_add
          (-excess μ k (y t))).hasDerivWithinAt (s := Ici z))
      (fun _ _ _ ↦ hε) (right_mem_Icc.2 ht.1)
    · have h2 : excess μ k (y 0) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hf 0 ⟨le_rfl, ht.1.trans ht.2⟩, h0] with a h1 h2
        rw [h1, Pi.zero_apply, max_eq_right (by linarith)]
      simp only [sub_self, h2] at h1
      linarith
    · intro x hx r hr
      have hx' := Ico_subset_Icc_self hx
      have htx := hsub x hx'
      have htx0 : t - x ∈ Ioc 0 T := ⟨sub_pos.2 hx.2, htx.2⟩
      set E := {a | k < f (t - x) a}
      -- compare with the linear functional `∫_E`, which touches `excess` at time `t - x`
      have hd : HasDerivWithinAt (fun z ↦ -setIntegralCLM μ E (y (t - z)))
          (setIntegralCLM μ E (y' (t - x))) (Icc 0 t) x := by
        have h1 := (hy _ htx0).scomp x (((hasDerivAt_id x).const_sub t).hasDerivWithinAt
          (s := Icc 0 t)) hsub
        have h2 := ((setIntegralCLM μ E).hasFDerivAt.comp_hasDerivWithinAt x h1).neg
        refine HasDerivWithinAt.congr_deriv (f := fun z ↦ -setIntegralCLM μ E (y (t - z))) h2 ?_
        rw [neg_one_smul, map_neg, neg_neg]
      have hneg : setIntegralCLM μ E (y' (t - x)) < r := by
        refine lt_of_le_of_lt ?_ hr
        rw [setIntegralCLM_apply, integral_congr_ae (ae_restrict_of_ae (hf' _ htx0))]
        exact h _ htx0
      refine ((hasDerivWithinAt_Ici_of_Icc hd hx).liminf_right_slope_le hneg).mp ?_
      filter_upwards [self_mem_nhdsWithin] with z hz h1
      refine lt_of_le_of_lt ?_ h1
      rw [slope_def_field, slope_def_field]
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.2 (le_of_lt hz))
      have h2 := le_excess k (y (t - z)) E
      have h3 := excess_eq k (y (t - x)) (hm _ htx) (hf _ htx)
      linarith
  have h1 : excess μ k (y t) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := key (ε / (t + 1)) (by have := ht.1; positivity)
    refine this.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith [ht.1])]
    nlinarith [ht.1]
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _)
    (integrable_excess k (y t))).1 (le_antisymm h1 (integral_nonneg fun _ ↦ le_max_right _ _))
  filter_upwards [h2, hf t ht] with a h3 h4
  have h5 : max (y t a - k) 0 = 0 := h3
  rw [h4] at h5
  linarith [max_eq_right_iff.1 h5]

/-- On a superlevel set, a function is on average at least as large as its mean. -/
lemma setIntegral_sub_mean_nonneg {ν : Measure α} [IsProbabilityMeasure ν] {z : α → ℝ}
    (hz : Integrable z ν) {E : Set α} (hE : MeasurableSet E) {l : ℝ} (h1 : ∀ a ∈ E, l ≤ z a)
    (h2 : ∀ a ∉ E, z a ≤ l) : 0 ≤ ∫ a in E, (z a - ∫ a, z a ∂ν) ∂ν := by
  rcases le_total (∫ a, z a ∂ν) l with h | h
  · exact setIntegral_nonneg hE fun a ha ↦ by linarith [h1 a ha]
  · have h3 : ∫ a in Eᶜ, (z a - ∫ a, z a ∂ν) ∂ν ≤ 0 :=
      setIntegral_nonpos hE.compl fun a ha ↦ by linarith [h2 a ha]
    have h4 := integral_add_compl hE (hz.sub (integrable_const (∫ a, z a ∂ν)))
    simp only [Pi.sub_apply] at h4
    rw [integral_sub hz (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self] at h4
    linarith

end MaximumPrinciple

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable (M : RegMDP S A)

/-- `q + τ Z - ∫ (q + τ Z) d𝛑(Z)`. -/
def centred (q Z : Bb (S × A)) (x : S × A) : ℝ :=
  q x + M.τ * Z x - ∫ a, (q (x.1, a) + M.τ * Z (x.1, a)) ∂M.policyB Z x.1

variable {M}

lemma isBdd_centred (q Z : Bb (S × A)) : IsBdd (M.centred q Z) := by
  have h : IsBdd fun x ↦ q x + M.τ * Z x := q.isBdd.add (Z.isBdd.const_mul _)
  exact h.sub ((h.integral_kernel (M.policyB Z)).comp measurable_fst)

lemma isL1_centred (q Z : Bb (S × A)) : IsL1 M.μ fun x ↦ -M.centred q Z x * M.dens Z x :=
  (IsBdd.mul (by simpa using (isBdd_centred (M := M) q Z).const_mul (-1)) (isBdd_dens _)).isL1

/-- The increasing function `σ Z` of the density contributes with the right sign. -/
lemma setIntegral_centred_le {q Z : Bb (S × A)} {B σ l : ℝ} (hσ : |σ| = 1) (hq : ‖q‖ ≤ B) (s : S) :
    σ * ∫ a in {a | l < σ * Z (s, a)}, -M.centred q Z (s, a) ∂M.policyB Z s
      ≤ 2 * B * (M.policyB Z s).real {a | l < σ * Z (s, a)} := by
  set ν := M.policyB Z s
  have hqs := q.isBdd.section_right s
  have hZs := Z.isBdd.section_right s
  have iq := hqs.integrable ν
  have iZ := hZs.integrable ν
  have hE : MeasurableSet {a | l < σ * Z (s, a)} :=
    measurableSet_lt measurable_const (hZs.1.const_mul σ)
  set E := {a | l < σ * Z (s, a)}
  have h1 := setIntegral_sub_mean_nonneg (iZ.const_mul σ) hE (fun a ha ↦ le_of_lt ha)
    fun a ha ↦ not_lt.1 ha
  have hqb : ∀ a, |q (s, a)| ≤ B := fun a ↦ (q.abs_apply_le _).trans hq
  have hmean : |∫ a, q (s, a) ∂ν| ≤ B := abs_integral_le_of_bdd hqb
  have h2 : ∀ a, σ * -M.centred q Z (s, a)
      ≤ 2 * B - M.τ * (σ * Z (s, a) - ∫ a, σ * Z (s, a) ∂ν) := fun a ↦ by
    have e : M.centred q Z (s, a) = q (s, a) - ∫ a, q (s, a) ∂ν
        + M.τ * (Z (s, a) - ∫ a, Z (s, a) ∂ν) := by
      rw [centred, integral_add iq (iZ.const_mul _), integral_const_mul]; ring
    have h3 : |σ * (q (s, a) - ∫ a, q (s, a) ∂ν)| ≤ 2 * B := by
      rw [abs_mul, hσ, one_mul]; exact (abs_sub _ _).trans (by linarith [hqb a])
    rw [e, integral_const_mul]
    linarith [neg_le_of_abs_le h3]
  have ic := ((isBdd_centred (M := M) q Z).section_right s).integrable ν
  have i1 : Integrable (fun a ↦ σ * Z (s, a) - ∫ a, σ * Z (s, a) ∂ν) ν :=
    (iZ.const_mul σ).sub (integrable_const _)
  rw [← integral_const_mul]
  refine (integral_mono (ic.neg.const_mul σ).integrableOn
    ((integrable_const (2 * B)).sub (i1.const_mul M.τ)).integrableOn h2).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (i1.const_mul M.τ).integrableOn, setIntegral_const,
    integral_const_mul, smul_eq_mul]
  linarith [mul_nonneg M.τ_pos.le h1]

lemma setIntegral_policyB (Z : Bb (S × A)) (s : S) (w : A → ℝ) {E : Set A} (hE : MeasurableSet E) :
    ∫ a in E, w a ∂M.policyB Z s = ∫ a in E, w a * M.dens Z (s, a) ∂M.μ := by
  rw [← integral_indicator hE, ← integral_indicator hE, integral_policyB]
  exact integral_congr_ae (.of_forall fun a ↦ by by_cases h : a ∈ E <;> simp [h])

/-- **Bound on the log-densities along an approximate Fisher–Rao flow.** If `π_t = 𝛑(Z_t)` is
continuous on `[0, T]` and solves
`∂_t π_t = -(q_t + τ ln (dπ_t/dμ) - ∫ (q_t + τ ln (dπ_t/dμ)) dπ_t) π_t` on `(0, T]`, and if
`‖q_t‖ ≤ B`, then `|ln (dπ_t/dμ)| ≤ ‖ln (dπ_0/dμ)‖ + 2 B t`. -/
theorem abs_log_density_le {T B : ℝ} {Z q : ℝ → Bb (S × A)} (hN : ∀ t ∈ Icc 0 T, M.Normalised (Z t))
    (hq : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ B)
    (hc : ContinuousOn (fun r ↦ toKerL1 M.μ (M.dens (Z r))) (Icc 0 T))
    (hd : ∀ t ∈ Ioc 0 T, HasDerivWithinAt (fun r ↦ toKerL1 M.μ (M.dens (Z r)))
      (toKerL1 M.μ fun x ↦ -M.centred (q t) (Z t) x * M.dens (Z t) x) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : S) : ∀ᵐ a ∂M.μ, |Z t (s, a)| ≤ ‖Z 0‖ + 2 * B * t := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hG := fun t ↦ isL1_centred (M := M) (q t) (Z t)
  -- `σ = 1` gives the upper bound and `σ = -1` the lower bound
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᵐ a ∂M.μ, σ * Z t (s, a) ≤ ‖Z 0‖ + 2 * B * t := by
    intro σ hσ
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
    set c : ℝ → ℝ := fun t ↦ σ * exp (-(σ * (2 * B) * t)) with hcdef
    have hlt : ∀ (l z t : ℝ), σ * exp (σ * l) < c t * exp z ↔ l + 2 * B * t < σ * z := by
      intro l z t
      rw [hcdef]
      simp only
      rw [mul_assoc, ← Real.exp_add]
      rcases hσ with rfl | rfl
      · simp only [one_mul, Real.exp_lt_exp]; constructor <;> intro h <;> linarith
      · simp only [neg_mul, one_mul, neg_lt_neg_iff, Real.exp_lt_exp]
        constructor <;> intro h <;> linarith
    have hcd : ∀ r, HasDerivAt c (c r * -(σ * (2 * B))) r := fun r ↦ by
      have h1 : HasDerivAt (fun r ↦ -(σ * (2 * B) * r)) (-(σ * (2 * B))) r := by
        exact ((hasDerivAt_id r).const_mul (σ * (2 * B))).neg.congr_deriv (by rw [mul_one])
      refine (h1.exp.const_mul σ).congr_deriv ?_
      simp only [hcdef]; ring
    have h1 := ae_le_of_setIntegral_deriv_nonpos (μ := M.μ) (k := σ * exp (σ * ‖Z 0‖))
      (y := fun r ↦ c r • lp.evalCLM ℝ (fun _ : S ↦ Lp ℝ 1 M.μ) (p := ∞) s
        (toKerL1 M.μ (M.dens (Z r))))
      (f := fun r a ↦ c r * exp (Z r (s, a)))
      (f' := fun r a ↦ c r * (-M.centred (q r) (Z r) (s, a) * exp (Z r (s, a)))
        + c r * -(σ * (2 * B)) * exp (Z r (s, a)))
      ((continuous_iff_continuousAt.2 fun r ↦ (hcd r).continuousAt).continuousOn.smul
        ((lp.evalCLM ℝ (fun _ : S ↦ Lp ℝ 1 M.μ) (p := ∞) s).continuous.comp_continuousOn hc))
      (fun r hr ↦ (hcd r).hasDerivWithinAt.smul
        ((lp.evalCLM ℝ (fun _ : S ↦ Lp ℝ 1 M.μ) (p := ∞) s).hasFDerivAt.comp_hasDerivWithinAt r
          (hd r hr)))
      (fun r _ ↦ ((Z r).isBdd.section_right s).1.exp.const_mul _)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_) (.of_forall fun a ↦ ?_) (fun r hr ↦ ?_) ht
    · filter_upwards [h1] with a ha
      by_contra! h2
      exact absurd ((hlt _ _ _).2 h2) (not_lt.2 ha)
    · filter_upwards [Lp.coeFn_smul (c r) ((toKerL1 M.μ (M.dens (Z r)) : S → Lp ℝ 1 M.μ) s),
        toKerL1_ae (μ := M.μ) (isBdd_dens (M := M) (Z r)).isL1 s] with a h1 h2
      refine h1.trans ?_
      rw [Pi.smul_apply, h2, (hN r hr).dens_eq, smul_eq_mul]
    · have e1 := toKerL1_ae (hG r) s
      have e2 := toKerL1_ae (μ := M.μ) (isBdd_dens (M := M) (Z r)).isL1 s
      filter_upwards [e1, e2,
        Lp.coeFn_add (c r • (toKerL1 M.μ (fun x ↦ -M.centred (q r) (Z r) x * M.dens (Z r) x)
          : S → Lp ℝ 1 M.μ) s) ((c r * -(σ * (2 * B))) •
          (toKerL1 M.μ (M.dens (Z r)) : S → Lp ℝ 1 M.μ) s),
        Lp.coeFn_smul (c r) ((toKerL1 M.μ (fun x ↦ -M.centred (q r) (Z r) x * M.dens (Z r) x)
          : S → Lp ℝ 1 M.μ) s),
        Lp.coeFn_smul (c r * -(σ * (2 * B))) ((toKerL1 M.μ (M.dens (Z r)) : S → Lp ℝ 1 M.μ) s)]
        with a h1 h2 h3 h4 h5
      refine h3.trans ?_
      rw [Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h1, h2,
        (hN r (Ioc_subset_Icc_self hr)).dens_eq,
        smul_eq_mul, smul_eq_mul]
    · refine not_lt.1 fun h2 ↦ ?_
      have h3 := (hlt _ _ _).1 h2
      have h4 : σ * Z 0 (s, a) ≤ ‖Z 0‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ1, one_mul]; exact (Z 0).abs_apply_le _
      linarith
    · replace hr := Ioc_subset_Icc_self hr
      have hset : {a | σ * exp (σ * ‖Z 0‖) < c r * exp (Z r (s, a))}
          = {a | ‖Z 0‖ + 2 * B * r < σ * Z r (s, a)} := by ext a; exact hlt _ _ _
      have hE : MeasurableSet {a | ‖Z 0‖ + 2 * B * r < σ * Z r (s, a)} :=
        measurableSet_lt measurable_const (((Z r).isBdd.section_right s).1.const_mul σ)
      have h3 := setIntegral_centred_le (M := M) (l := ‖Z 0‖ + 2 * B * r) hσ1 (hq r hr) (Z := Z r) s
      rw [hset]
      set E := {a | ‖Z 0‖ + 2 * B * r < σ * Z r (s, a)}
      have h4 : (M.policyB (Z r) s).real E = ∫ a in E, exp (Z r (s, a)) ∂M.μ := by
        have := setIntegral_policyB (M := M) (Z r) s (fun _ ↦ 1) hE
        simpa [(hN r hr).dens_eq] using this
      rw [setIntegral_policyB _ _ _ hE, h4] at h3
      simp_rw [(hN r hr).dens_eq] at h3
      have i1 := ((hG r).1 s)
      simp_rw [(hN r hr).dens_eq] at i1
      have i2 := ((isBdd_dens (M := M) (Z r)).section_right s).integrable M.μ
      simp_rw [(hN r hr).dens_eq] at i2
      rw [integral_add (i1.const_mul _).integrableOn (i2.const_mul _).integrableOn,
        integral_const_mul, integral_const_mul]
      have hpos : 0 < σ * c r := by
        rw [hcdef]; simp only; rw [← mul_assoc, hσ2, one_mul]; exact Real.exp_pos _
      have h5 := mul_le_mul_of_nonneg_left h3 hpos.le
      have h6 : σ * c r * (σ * ∫ a in E, -M.centred (q r) (Z r) (s, a) * exp (Z r (s, a)) ∂M.μ)
          = c r * ∫ a in E, -M.centred (q r) (Z r) (s, a) * exp (Z r (s, a)) ∂M.μ := by
        linear_combination (c r * ∫ a in E, -M.centred (q r) (Z r) (s, a) * exp (Z r (s, a)) ∂M.μ)
          * hσ2
      rw [h6] at h5
      linarith
  filter_upwards [key 1 (.inl rfl), key (-1) (.inr rfl)] with a h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Approximate flows -/

lemma MemPiMu.exists_normalised {κ : Kernel S A} (h : M.MemPiMu κ) :
    ∃ Z, κ = M.policyB Z ∧ M.Normalised Z := by
  obtain ⟨Z, rfl⟩ := M.memPiMu_iff_exists_policyB.1 h
  exact ⟨M.normalise Z, (policyB_normalise Z).symm, normalised_normalise Z⟩

variable (M) in
/-- The right-hand side `-(q + τ ln (dκ/dμ) - ∫ (q + τ ln (dκ/dμ)) dκ) κ(da | s)` of the approximate
Fisher–Rao flow (2.11), as an element of `KerL1 S μ`. -/
def approxField (q : Bb (S × A)) (κ : Kernel S A) : KerL1 S M.μ :=
  toKerL1 M.μ fun x ↦ -(q x + M.τ * llr (κ x.1) M.μ x.2
    - ∫ a, (q (x.1, a) + M.τ * llr (κ x.1) M.μ a) ∂κ x.1) * M.density κ x

variable (M) in
/-- `(π_t) = κ` is a solution in `C(I; Π_μ)` of the approximate Fisher–Rao flow (2.11) with the
functions `Q_t ∈ B_b(S × A)`, where `I ⊆ [0, ∞)`: the equation
`∂_t π_t(da | s) = -(Q_t + τ ln (dπ_t/dμ) - ∫ (Q_t + τ ln (dπ_t/dμ)) dπ_t)(s, a) π_t(da | s)` holds
for all `t ∈ I` with `t > 0`. The derivative is taken with respect to the norm `sup_s ‖k(· | s)‖`,
and is one-sided at the end points of `I`. -/
structure IsApproxFRFlow (I : Set ℝ) (Q : ℝ → Bb (S × A)) (κ : ℝ → Kernel S A) : Prop where
  memPiMu : ∀ t ∈ I, M.MemPiMu (κ t)
  continuousOn : ContinuousOn (fun t ↦ M.kerDens (κ t)) I
  hasDerivWithinAt : ∀ t ∈ I, 0 < t →
    HasDerivWithinAt (fun r ↦ M.kerDens (κ r)) (M.approxField (Q t) (κ t)) I t

lemma llr_policyB_ae {Z : Bb (S × A)} (hZ : M.Normalised Z) (s : S) :
    llr (M.policyB Z s) M.μ =ᵐ[M.μ] fun a ↦ Z (s, a) := by
  have h := log_rnDeriv_tilted_left_self (μ := M.μ) (integrable_exp_of_bdd
    (Z.isBdd.section_right s).1 fun a ↦ Z.abs_apply_le _)
  rw [(M.isGibbs_policyB Z).2 s]
  filter_upwards [h] with a ha
  rw [llr, ha, hZ s, Real.log_one, sub_zero]

lemma approxField_policyB {Z : Bb (S × A)} (hZ : M.Normalised Z) (q : Bb (S × A)) :
    M.approxField q (M.policyB Z) = toKerL1 M.μ fun x ↦ -M.centred q Z x * M.dens Z x := by
  refine (toKerL1_congr (isL1_centred q Z) fun s ↦ ?_).symm
  have h := llr_policyB_ae hZ s
  have hi : ∫ a, (q (s, a) + M.τ * llr (M.policyB Z s) M.μ a) ∂M.policyB Z s
      = ∫ a, (q (s, a) + M.τ * Z (s, a)) ∂M.policyB Z s := by
    refine integral_congr_ae ?_
    filter_upwards [((M.isGibbs_policyB Z).absolutelyContinuous s).ae_eq h] with a ha
    rw [ha]
  filter_upwards [h, density_policyB Z s] with a h1 h2
  simp only [centred, hi, h1, h2]

section Flow

variable {I J : Set ℝ} {Q : ℝ → Bb (S × A)} {κ : ℝ → Kernel S A} {T B : ℝ}

lemma IsApproxFRFlow.mono (hκ : M.IsApproxFRFlow I Q κ) (hJ : J ⊆ I) : M.IsApproxFRFlow J Q κ :=
  ⟨fun t ht ↦ hκ.memPiMu t (hJ ht), hκ.continuousOn.mono hJ,
    fun t ht h0 ↦ (hκ.hasDerivWithinAt t (hJ ht) h0).mono hJ⟩

/-- Along a solution of the approximate Fisher–Rao flow on `[0, T]` with `‖Q_t‖ ≤ B`, the
log-densities `ln (dπ_t/dμ)` are bounded uniformly in `t`. -/
theorem IsApproxFRFlow.exists_bound (hκ : M.IsApproxFRFlow (Icc 0 T) Q κ)
    (hQ : ∀ t ∈ Icc 0 T, ‖Q t‖ ≤ B) :
    ∃ L, ∀ t ∈ Icc 0 T, ∃ Z, κ t = M.policyB Z ∧ M.Normalised Z ∧ ‖Z‖ ≤ L := by
  choose! ζ hζ hN using fun t ht ↦ (hκ.memPiMu t ht).exists_normalised
  have he : EqOn (fun r ↦ toKerL1 M.μ (M.dens (ζ r))) (fun r ↦ M.kerDens (κ r)) (Icc 0 T) :=
    fun r hr ↦ by simp only [hζ r hr, kerDens_policyB]
  have hbd := fun t (ht : t ∈ Icc 0 T) s ↦ abs_log_density_le hN hQ (hκ.continuousOn.congr he)
    (fun r hr ↦ by
      have hr' := Ioc_subset_Icc_self hr
      have h1 := hκ.hasDerivWithinAt r hr' hr.1
      rw [hζ r hr', approxField_policyB (hN r hr')] at h1
      exact h1.congr he (he hr')) ht s
  -- choose a bounded version of the log-density
  refine ⟨‖ζ 0‖ + 2 * B * T, fun t ht ↦ ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQ t ht)
  have hT : 0 ≤ T := ht.1.trans ht.2
  set L := ‖ζ 0‖ + 2 * B * T
  have hc : ∀ s, (fun a ↦ (ζ t).clamp L (s, a)) =ᵐ[M.μ] fun a ↦ ζ t (s, a) := fun s ↦ by
    filter_upwards [hbd t ht s] with a ha
    have h1 : |ζ t (s, a)| ≤ L := ha.trans (by simp only [L]; gcongr; exact ht.2)
    rw [Bb.clamp_apply, min_eq_left (abs_le.1 h1).2, max_eq_right (abs_le.1 h1).1]
  have hcN : M.Normalised ((ζ t).clamp L) := fun s ↦ by
    rw [← hN t ht s]
    refine integral_congr_ae ?_
    filter_upwards [hc s] with a ha
    rw [ha]
  refine ⟨_, (hζ t ht).trans (policyB_eq_of_ae fun s ↦ ?_), hcN,
    Bb.norm_clamp_le (by positivity) _⟩
  filter_upwards [hc s] with a ha
  rw [(hN t ht).dens_eq, hcN.dens_eq, ha]

end Flow

end RegMDP

end FisherRaoMDP
