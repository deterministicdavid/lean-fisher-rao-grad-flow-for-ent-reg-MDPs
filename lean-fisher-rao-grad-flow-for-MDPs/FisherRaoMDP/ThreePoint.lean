module

public import FisherRaoMDP.Differentiability

/-!
# Mixtures of Gibbs measures and the three point lemma

For a probability measure `μ` let `M_μ = {𝐦(f) | f ∈ B_b}`, where `𝐦(f) ∝ exp f dμ`.

* `mix_tilted`: a mixture of elements of `M_μ` lies in `M_μ`, with an explicit log-density.
* `toReal_klDiv_mix_le`: `KL((1 - ε) ν + ε m | ν) = O(ε²)` if `m = ν.tilted h` with `h` bounded.
* `three_point`: Lemma 4.9 of the paper (three point lemma), for a convex function `G` on `M_μ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal NNReal

noncomputable section

namespace FisherRaoMDP

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {f g h : α → ℝ} {a b : ℝ≥0}

/-! ### Mixtures of tilted measures -/

lemma IsBdd.integrable_exp (hf : IsBdd f) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ exp (f x)) μ :=
  let ⟨_, hC⟩ := hf.2
  integrable_exp_of_bdd hf.1 hC

omit [IsProbabilityMeasure μ] in
lemma tilted_of_integral_eq_one (h : ∫ x, exp (f x) ∂μ = 1) :
    μ.tilted f = μ.withDensity fun x ↦ ENNReal.ofReal (exp (f x)) := by
  simp [Measure.tilted, h]

/-- Subtracting the logarithm of the normalising constant does not change the tilted measure. -/
lemma tilted_sub_log (hf : IsBdd f) :
    (∫ x, exp (f x - log (∫ y, exp (f y) ∂μ)) ∂μ = 1) ∧
      μ.tilted (fun x ↦ f x - log (∫ y, exp (f y) ∂μ)) = μ.tilted f := by
  obtain ⟨hm, C, hC⟩ := hf
  have hpos := integral_exp_pos_of_bdd (μ := μ) hm hC
  have h : ∀ x, exp (f x - log (∫ y, exp (f y) ∂μ)) = exp (f x) / ∫ y, exp (f y) ∂μ := fun x ↦ by
    rw [Real.exp_sub, Real.exp_log hpos]
  have h1 : ∫ x, exp (f x - log (∫ y, exp (f y) ∂μ)) ∂μ = 1 := by
    simp_rw [h, integral_div]; exact div_self hpos.ne'
  refine ⟨h1, ?_⟩
  rw [tilted_of_integral_eq_one h1, Measure.tilted]
  simp_rw [h]

/-- A mixture of Gibbs measures is a Gibbs measure. -/
lemma mix_tilted (hf : IsBdd f) (hg : IsBdd g) (hf1 : ∫ x, exp (f x) ∂μ = 1)
    (hg1 : ∫ x, exp (g x) ∂μ = 1) (hab : a + b = 1) :
    a • μ.tilted f + b • μ.tilted g
      = μ.tilted fun x ↦ log (a * exp (f x) + b * exp (g x)) := by
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have hpos : ∀ x, 0 < a * exp (f x) + b * exp (g x) := fun x ↦ by
    rcases eq_or_ne a 0 with rfl | ha
    · have : (b : ℝ) = 1 := by simpa using hab'
      simp [this, Real.exp_pos]
    · have : (0 : ℝ) < a := by positivity
      positivity
  have hm := hf.1
  have hm' := hg.1
  have h1 : ∫ x, exp (log (a * exp (f x) + b * exp (g x))) ∂μ = 1 := by
    simp_rw [Real.exp_log (hpos _)]
    rw [integral_add ((hf.integrable_exp μ).const_mul _) ((hg.integrable_exp μ).const_mul _),
      integral_const_mul, integral_const_mul, hf1, hg1, mul_one, mul_one, hab']
  rw [tilted_of_integral_eq_one hf1, tilted_of_integral_eq_one hg1, tilted_of_integral_eq_one h1]
  simp_rw [Real.exp_log (hpos _)]
  ext s hs
  simp only [_root_.add_apply, _root_.smul_apply, withDensity_apply _ hs, ENNReal.smul_def,
    smul_eq_mul]
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg a),
    ENNReal.ofReal_mul (NNReal.coe_nonneg b), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- The log-density of a mixture, relative to its first component, is of order `b`. -/
lemma abs_log_mix_le {a b d D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hd : |d| ≤ D) :
    |log (a + b * exp d)| ≤ b * exp D := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  have hconv : exp (b * d) ≤ a + b * exp d := by
    simpa using convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ d) ha hb hab
  have hpos : 0 < a + b * exp d := (Real.exp_pos _).trans_le hconv
  have hD := Real.add_one_le_exp D
  refine abs_le.2 ⟨?_, ?_⟩
  · refine le_trans ?_ ((Real.le_log_iff_exp_le hpos).2 hconv)
    nlinarith
  · have h3 := Real.log_le_sub_one_of_pos hpos
    have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hb
    linarith

lemma isBdd_log_mix (hf : IsBdd f) (hg : IsBdd g) (hab : a + b = 1) :
    IsBdd fun x ↦ log (a * exp (f x) + b * exp (g x)) := by
  have hm := hf.1
  have hm' := hg.1
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := (hg.sub hf).2
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  refine ⟨by fun_prop, C + b * exp D, fun x ↦ ?_⟩
  have h1 : a * exp (f x) + b * exp (g x) = exp (f x) * (a + b * exp (g x - f x)) := by
    rw [Real.exp_sub]; field_simp
  have hpos : 0 < a + b * exp (g x - f x) := (Real.exp_pos (b * (g x - f x))).trans_le (by
    simpa using convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (g x - f x)) a.2 b.2 hab')
  beta_reduce
  rw [h1, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  exact (abs_add_le _ _).trans (add_le_add (hC x) (abs_log_mix_le a.2 b.2 hab' (hD x)))

/-- `KL(ν.tilted h | ν) ≤ 20 ‖h‖²`, without a smallness condition on `h`. -/
lemma toReal_klDiv_tilted_le_sq' {δ : ℝ} (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) :
    (klDiv (ν.tilted h) ν).toReal ≤ 20 * δ ^ 2 := by
  rcases le_total δ 1 with h1 | h1
  · exact toReal_klDiv_tilted_le_sq hh hδ h1
  · exact (toReal_klDiv_tilted_le hh hδ).trans (by nlinarith)

/-- `KL(a ν + b m | ν) = O(b²)` for `a + b = 1` and `m = ν.tilted h` with `h` bounded. -/
lemma toReal_klDiv_mix_le (hh : IsBdd h) (hh1 : ∫ x, exp (h x) ∂ν = 1) {D : ℝ}
    (hD : ∀ x, |h x| ≤ D) (hab : a + b = 1) :
    klDiv (a • ν + b • ν.tilted h) ν ≠ ∞ ∧
      (klDiv (a • ν + b • ν.tilted h) ν).toReal ≤ 20 * (b * exp D) ^ 2 := by
  have h0 : IsBdd fun _ : α ↦ (0 : ℝ) := ⟨measurable_const, 0, by simp⟩
  have h1 := mix_tilted (μ := ν) h0 hh (by simp) hh1 hab
  have h2 : ν.tilted (fun _ ↦ (0 : ℝ)) = ν := by simp
  rw [h2] at h1
  simp only [Real.exp_zero, mul_one] at h1
  have hm := hh.1
  have h3 : Measurable fun x ↦ log (a + b * exp (h x)) := by fun_prop
  have h4 : ∀ x, |log (a + b * exp (h x))| ≤ b * exp D := fun x ↦
    abs_log_mix_le a.2 b.2 (by exact_mod_cast hab) (hD x)
  rw [h1]
  exact ⟨klDiv_tilted_ne_top h3 h4, toReal_klDiv_tilted_le_sq' h3 h4⟩

/-! ### The set `M_μ` -/

/-- `M_μ = {𝐦(f) | f ∈ B_b}`, where `𝐦(f)(dx) = exp (f(x)) μ(dx) / ∫ exp f dμ`. -/
def gibbsSet (μ : Measure α) : Set (Measure α) := {m | ∃ f, IsBdd f ∧ m = μ.tilted f}

lemma isProbabilityMeasure_of_mem_gibbsSet {m : Measure α} (hm : m ∈ gibbsSet μ) :
    IsProbabilityMeasure m := by
  obtain ⟨f, hf, rfl⟩ := hm
  exact isProbabilityMeasure_tilted (hf.integrable_exp μ)

/-- `M_μ` is convex. -/
lemma convex_gibbsSet : Convex ℝ≥0 (gibbsSet μ) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b - - hab
  obtain ⟨hf1, hf2⟩ := tilted_sub_log (μ := μ) hf
  obtain ⟨hg1, hg2⟩ := tilted_sub_log (μ := μ) hg
  have hc : ∀ c : ℝ, IsBdd fun _ : α ↦ c := fun c ↦ ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩
  have hf' := hf.sub (hc (log (∫ y, exp (f y) ∂μ)))
  have hg' := hg.sub (hc (log (∫ y, exp (g y) ∂μ)))
  exact ⟨_, isBdd_log_mix hf' hg' hab, by rw [← mix_tilted hf' hg' hf1 hg1 hab, hf2, hg2]⟩

/-- Two elements of `M_μ` have a bounded log-density with respect to each other. -/
lemma exists_tilted_of_mem_gibbsSet {m m' : Measure α} (hm : m ∈ gibbsSet μ)
    (hm' : m' ∈ gibbsSet μ) : ∃ h, IsBdd h ∧ ∫ x, exp (h x) ∂m' = 1 ∧ m = m'.tilted h := by
  have := isProbabilityMeasure_of_mem_gibbsSet hm'
  obtain ⟨f, hf, rfl⟩ := hm
  obtain ⟨g, hg, rfl⟩ := hm'
  have h1 : (μ.tilted g).tilted (fun x ↦ f x - g x) = μ.tilted f := by
    rw [tilted_tilted (hg.integrable_exp μ)]
    congr 1
    ext x
    simp
  obtain ⟨h2, h3⟩ := tilted_sub_log (μ := μ.tilted g) (hf.sub hg)
  exact ⟨_, (hf.sub hg).sub ⟨measurable_const, _, fun _ ↦ le_rfl⟩, h2, by rw [h3, h1]⟩

/-! ### The three point lemma -/

/-- `KL(m | m') - KL(m | m^*)` is an affine function of `m ∈ M_μ`. -/
lemma exists_klDiv_sub_eq {m' mstar : Measure α} (hm' : m' ∈ gibbsSet μ)
    (hs : mstar ∈ gibbsSet μ) : ∃ (q : α → ℝ) (c : ℝ), IsBdd q ∧ ∀ m ∈ gibbsSet μ,
      (klDiv m m').toReal = (klDiv m mstar).toReal + ∫ x, q x ∂m - c := by
  have := isProbabilityMeasure_of_mem_gibbsSet hs
  obtain ⟨h, hh, -, rfl⟩ := exists_tilted_of_mem_gibbsSet hm' hs
  obtain ⟨C, hC⟩ := hh.2
  refine ⟨fun x ↦ -1 * h x, softmin 1 mstar fun x ↦ -1 * h x, hh.const_mul _, fun m hm ↦ ?_⟩
  have := isProbabilityMeasure_of_mem_gibbsSet hm
  obtain ⟨g, hg, -, rfl⟩ := exists_tilted_of_mem_gibbsSet hm hs
  obtain ⟨D, hD⟩ := hg.2
  have h1 := integral_add_klDiv_eq (μ := mstar) (m := mstar.tilted g) (q := fun x ↦ -1 * h x)
    (C := C) one_pos (hh.const_mul _).1 (fun x ↦ by simpa using hC x)
    (klDiv_tilted_ne_top hg.1 hD)
  simp only [one_mul, inv_one, neg_mul, neg_neg] at h1 ⊢
  linarith

/-- **Lemma 4.9** (three point lemma). Let `G : M_μ → ℝ` be convex, let `m' ∈ M_μ`, and let `m^*`
be a minimiser of `m ↦ G(m) + KL(m | m')` over `M_μ`. Then for all `m ∈ M_μ`,
`G(m) + KL(m | m') ≥ G(m^*) + KL(m | m^*) + KL(m^* | m')`. -/
theorem three_point {G : Measure α → ℝ} (hG : ConvexOn ℝ≥0 (gibbsSet μ) G)
    {m' mstar m : Measure α} (hm' : m' ∈ gibbsSet μ) (hs : mstar ∈ gibbsSet μ)
    (hmin : IsMinOn (fun m ↦ G m + (klDiv m m').toReal) (gibbsSet μ) mstar)
    (hm : m ∈ gibbsSet μ) :
    G mstar + (klDiv m mstar).toReal + (klDiv mstar m').toReal
      ≤ G m + (klDiv m m').toReal := by
  have := isProbabilityMeasure_of_mem_gibbsSet hs
  have := isProbabilityMeasure_of_mem_gibbsSet hm
  obtain ⟨q, c, hq, hKL⟩ := exists_klDiv_sub_eq hm' hs
  obtain ⟨h, hh, hh1, hmh⟩ := exists_tilted_of_mem_gibbsSet hm hs
  obtain ⟨D, hD⟩ := hh.2
  have e1 := hKL m hm
  have e2 := hKL mstar hs
  rw [klDiv_self, ENNReal.toReal_zero, zero_add] at e2
  -- compare `m^*` with `(1 - ε) m^* + ε m`
  have key : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, G mstar + (klDiv m mstar).toReal + (klDiv mstar m').toReal
      - (G m + (klDiv m m').toReal) ≤ ε * (20 * exp D ^ 2) := fun ε hε ↦ by
    lift ε to ℝ≥0 using hε.1.le
    have hε1 : ε ≤ 1 := by exact_mod_cast hε.2.le
    have hab : (1 - ε) + ε = 1 := tsub_add_cancel_of_le hε1
    have hab' : ((1 - ε : ℝ≥0) : ℝ) = 1 - ε := by rw [NNReal.coe_sub hε1, NNReal.coe_one]
    have hmem := convex_gibbsSet hs hm zero_le zero_le hab
    have h1 := hG.2 hs hm zero_le zero_le hab
    have h2 : G mstar + _ ≤ G _ + _ := hmin hmem
    have h3 := (toReal_klDiv_mix_le hh hh1 hD hab).2
    rw [← hmh] at h3
    have h4 := hKL _ hmem
    rw [integral_add_measure ((hq.integrable _).smul_measure_nnreal)
      ((hq.integrable _).smul_measure_nnreal), integral_smul_nnreal_measure,
      integral_smul_nnreal_measure] at h4
    simp only [NNReal.smul_def, smul_eq_mul, hab'] at h1 h4
    have h5 : ε * (G mstar + (klDiv m mstar).toReal + (klDiv mstar m').toReal
        - (G m + (klDiv m m').toReal)) ≤ ε * (ε * (20 * exp D ^ 2)) := by
      rw [e1, e2]
      nlinarith
    exact le_of_mul_le_mul_left h5 hε.1
  refine sub_nonpos.1 (ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (f := fun ε ↦ ε * (20 * exp D ^ 2)) ?_ ?_)
  · have : ContinuousWithinAt (fun ε : ℝ ↦ ε * (20 * exp D ^ 2)) (Set.Ioi 0) 0 := by fun_prop
    simpa [ContinuousWithinAt] using this
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using key ε hε

end FisherRaoMDP
