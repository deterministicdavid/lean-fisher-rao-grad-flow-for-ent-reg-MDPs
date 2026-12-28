module

public import FisherRaoMDP.FisherRaoUniqueness

/-!
# Stability of the Fisher–Rao flow

`RegMDP.stability`: Theorem 2.10 of the paper. Along a solution of the approximate Fisher–Rao flow
(2.11) with functions `Q_t`, the smallest value up to time `t` is at most the optimal value plus
`τ / ((1 - γ) (e^{τt} - 1))` times the initial divergence and a weighted time integral of the error
`Q^{π_r}_τ - Q_r`.

With `y(t) = ∫ KL(π^*_τ | π_t) dd^{π^*_τ}_ρ`, the proof rests on the identity
`y' = -(1 - γ) (V^{π_t}_τ(ρ) - V^*_τ(ρ)) - τ y + E_t`, where `E_t` is the integral of
`Q^{π_t}_τ - Q_t` with respect to `(π_t - π^*_τ) ⊗ d^{π^*_τ}_ρ`. The flow is differentiable in the
norm `sup_s ‖·‖` only, so `y` is differentiated with a second order expansion of the logarithm,
using that the log-densities are bounded on `[0, T]` (`IsApproxFRFlow.exists_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Second order expansion of the logarithm at `exp a`, on `[exp (-L), exp L]`. -/
lemma abs_sub_sub_le_exp_mul_sq {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |b - a - (exp b - exp a) * exp (-a)| ≤ exp (2 * L) * (exp b - exp a) ^ 2 := by
  have h1 := Real.add_one_le_exp (b - a)
  have h2 := Real.add_one_le_exp (a - b)
  have h3 : exp (-a - b) ≤ exp (2 * L) :=
    Real.exp_le_exp.2 (by linarith [neg_le_of_abs_le ha, neg_le_of_abs_le hb])
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (exp b - exp a))
  have h5 : exp (-a - b) * (exp b - exp a) ^ 2 = exp (b - a) + exp (a - b) - 2 := by
    simp only [Real.exp_sub, Real.exp_neg]
    field_simp
    ring
  have h6 : (exp b - exp a) * exp (-a) = exp (b - a) - 1 := by
    simp only [Real.exp_sub, Real.exp_neg]
    field_simp
  rw [h6, abs_le]
  constructor <;> linarith [mul_nonneg (Real.exp_pos (2 * L)).le (sq_nonneg (exp b - exp a))]

/-- If `ν ≪ ρ` and `dν/dρ ≤ C` almost everywhere, then `ν ≤ C ρ`. -/
lemma le_smul_of_essSup_rnDeriv_le {α : Type*} [MeasurableSpace α] {ν ρ : Measure α} [SigmaFinite ν]
    [SigmaFinite ρ] (h : ν ≪ ρ) {C : ℝ≥0∞} (hC : essSup (ν.rnDeriv ρ) ρ ≤ C) : ν ≤ C • ρ := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν ρ h]
  rw [← withDensity_const]
  exact withDensity_mono ((ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans hC)

/-- `‖φ‖_{L¹(S × A, ρ ⊗ (π + π') / 2)}`. -/
def l1Err (ρ : Measure S) (κ κ' : Kernel S A) (φ : S × A → ℝ) : ℝ :=
  ∫ x, |φ x| ∂((2⁻¹ : ℝ≥0∞) • (ρ ⊗ₘ (κ + κ')))

lemma l1Err_eq (ρ : Measure S) [IsProbabilityMeasure ρ] (κ κ' : Kernel S A) [IsMarkovKernel κ]
    [IsMarkovKernel κ'] {φ : S × A → ℝ} (hφ : IsBdd φ) : 2 * l1Err ρ κ κ' φ
      = ∫ s, ∫ a, |φ (s, a)| ∂κ s ∂ρ + ∫ s, ∫ a, |φ (s, a)| ∂κ' s ∂ρ := by
  have h : IsBdd fun x ↦ |φ x| := ⟨hφ.1.abs, hφ.2.imp fun _ h x ↦ (abs_abs _).trans_le (h x)⟩
  rw [l1Err, integral_smul_measure, Measure.compProd_add_right,
    integral_add_measure (h.integrable _) (h.integrable _),
    Measure.integral_compProd (h.integrable _), Measure.integral_compProd (h.integrable _)]
  simp

namespace RegMDP

variable {M : RegMDP S A}

/-! ### Differentiation of the divergence -/

section Derivative

variable {I : Set ℝ} {Z : ℝ → Bb (S × A)} {L t : ℝ} {d Y : Bb (S × A)}

lemma exists_integral_policyB_le (M : RegMDP S A) (Y : Bb (S × A)) :
    ∃ P, 0 ≤ P ∧ ∀ (s : S) (w : A → ℝ), Integrable w M.μ → (∀ a, 0 ≤ w a) →
      ∫ a, w a ∂M.policyB Y s ≤ P * ∫ a, w a ∂M.μ := by
  obtain ⟨hm, P, hP⟩ := isBdd_dens (M := M) Y
  refine ⟨|P|, abs_nonneg P, fun s w hw h0 ↦ ?_⟩
  rw [integral_policyB, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun a ↦ mul_nonneg (h0 a) (dens_pos Y _).le)
    (hw.const_mul _) (.of_forall fun a ↦ ?_)
  simp only
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hP _).trans (le_abs_self P))) (h0 a)

/-- If `t ↦ 𝛑(Z_t)` is continuous in the norm `sup_s ‖·‖` and `Z_t = ln (d𝛑(Z_t)/dμ)` is bounded,
then the integrals of `Z_t` against a policy in `Π_μ` are continuous. -/
lemma continuousOn_integral_log (hN : ∀ r ∈ I, M.Normalised (Z r)) (hL : ∀ r ∈ I, ‖Z r‖ ≤ L)
    (hc : ContinuousOn (fun r ↦ toKerL1 M.μ (M.dens (Z r))) I) (Y : Bb (S × A)) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    ContinuousOn (fun r ↦ ∫ s, ∫ a, Z r (s, a) ∂M.policyB Y s ∂ν) I := by
  intro t ht
  obtain ⟨P, hP0, hP⟩ := exists_integral_policyB_le M Y
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hc t ht)).const_mul (exp L * P)
  rw [mul_zero] at h1
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have i := fun (Z : Bb (S × A)) ↦ (Z.isBdd.integral_kernel (M.policyB Y)).integrable ν
  have ia := fun (Z : Bb (S × A)) s ↦ (Z.isBdd.section_right s).integrable (M.policyB Y s)
  have hb := (isBdd_dens (M := M) (Z r)).sub (isBdd_dens (M := M) (Z t))
  rw [← integral_sub (i _) (i _), ← toKerL1_sub (isBdd_dens _).isL1 (isBdd_dens _).isL1]
  refine abs_integral_le_of_bdd fun s ↦ ?_
  have hi : Integrable (fun a ↦ |M.dens (Z r) (s, a) - M.dens (Z t) (s, a)|) M.μ :=
    (hb.isL1.1 s).abs
  rw [← integral_sub (ia _ s) (ia _ s)]
  calc |∫ a, (Z r (s, a) - Z t (s, a)) ∂M.policyB Y s|
      ≤ ∫ a, |Z r (s, a) - Z t (s, a)| ∂M.policyB Y s := abs_integral_le_integral_abs
    _ ≤ P * ∫ a, |Z r (s, a) - Z t (s, a)| ∂M.μ := hP s _
        (((Z r).isBdd.sub (Z t).isBdd).isL1.1 s).abs fun a ↦ abs_nonneg _
    _ ≤ P * ∫ a, exp L * |M.dens (Z r) (s, a) - M.dens (Z t) (s, a)| ∂M.μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono
          (((Z r).isBdd.sub (Z t).isBdd).isL1.1 s).abs (hi.const_mul _) fun a ↦ ?_) hP0
        simp only
        rw [(hN r hr).dens_eq, (hN t ht).dens_eq]
        exact abs_sub_le_exp_mul (((Z r).abs_apply_le _).trans (hL r hr))
          (((Z t).abs_apply_le _).trans (hL t ht))
    _ ≤ _ := by
        rw [integral_const_mul, mul_left_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (integral_abs_le_norm hb.isL1 s)
          (mul_nonneg (Real.exp_pos L).le hP0)

/-- If `t ↦ 𝛑(Z_t)` is differentiable in the norm `sup_s ‖·‖` with derivative `d 𝛑(Z_t)`, and if
`Z_t = ln (d𝛑(Z_t)/dμ)` is bounded, then the integrals of `Z_t` against a policy in `Π_μ` have the
derivative `∫∫ d dκ dν`. -/
lemma hasDerivWithinAt_integral_log (ht : t ∈ I) (hN : ∀ r ∈ I, M.Normalised (Z r))
    (hL : ∀ r ∈ I, ‖Z r‖ ≤ L) (hd : HasDerivWithinAt (fun r ↦ toKerL1 M.μ (M.dens (Z r)))
      (toKerL1 M.μ fun x ↦ d x * M.dens (Z t) x) I t) (Y : Bb (S × A)) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    HasDerivWithinAt (fun r ↦ ∫ s, ∫ a, Z r (s, a) ∂M.policyB Y s ∂ν)
      (∫ s, ∫ a, d (s, a) ∂M.policyB Y s ∂ν) I t := by
  obtain ⟨P, hP0, hP⟩ := exists_integral_policyB_le M Y
  rw [hasDerivWithinAt_iff_isLittleO] at hd ⊢
  set E := exp L
  have hE : 0 < E := Real.exp_pos L
  set D := ‖d‖ * E
  have hD : 0 ≤ D := by positivity
  set K := exp (2 * L) * (2 * E + D) + E
  have hK : 0 ≤ K := by positivity
  have h1 := ((Asymptotics.isLittleO_pow_sub_sub t one_lt_two).mono
    (nhdsWithin_le_nhds (s := I))).const_mul_left (exp (2 * L) * D ^ 2)
  have h2 := hd.norm_left.const_mul_left (P * K)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO (h1.add h2)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds t one_pos)]
    with r hr hr1
  set h := r - t
  have hh : |h| ≤ 1 := by simpa [Real.dist_eq] using hr1
  have bp := isBdd_dens (M := M) (Z t)
  have bp' := isBdd_dens (M := M) (Z r)
  have bdp := d.isBdd.mul bp
  -- the remainder in `KerL1 S μ`
  let e : S × A → ℝ := fun x ↦ M.dens (Z r) x - M.dens (Z t) x - h * (d x * M.dens (Z t) x)
  have be : IsBdd e := (bp'.sub bp).sub (bdp.const_mul h)
  rw [← toKerL1_sub bp'.isL1 bp.isL1, ← toKerL1_const_mul bdp.isL1,
    ← toKerL1_sub (bp'.sub bp).isL1 (bdp.const_mul h).isL1]
  change _ ≤ 1 * ‖exp (2 * L) * D ^ 2 * ‖h‖ ^ 2 + P * K * ‖toKerL1 M.μ e‖‖
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  refine le_trans ?_ (le_abs_self _)
  -- pointwise estimate
  have key : ∀ x, |Z r x - Z t x - h * d x| ≤ exp (2 * L) * D ^ 2 * h ^ 2 + K * |e x| := fun x ↦ by
    have hr0 := ((Z r).abs_apply_le x).trans (hL r hr)
    have ht0 := ((Z t).abs_apply_le x).trans (hL t ht)
    have h3 := abs_sub_sub_le_exp_mul_sq ht0 hr0
    have hpt : exp (Z t x) ≤ E := Real.exp_le_exp.2 (le_of_abs_le ht0)
    have hpr : exp (Z r x) ≤ E := Real.exp_le_exp.2 (le_of_abs_le hr0)
    have hpi : exp (-Z t x) ≤ E := Real.exp_le_exp.2 (by linarith [neg_le_of_abs_le ht0])
    have he : e x = exp (Z r x) - exp (Z t x) - h * (d x * exp (Z t x)) := by
      simp only [e, (hN r hr).dens_eq, (hN t ht).dens_eq]
    set p := exp (Z t x)
    set p' := exp (Z r x)
    have hp : 0 < p := Real.exp_pos _
    have hp' : 0 < p' := Real.exp_pos _
    set v := h * (d x * p) with hv
    have hvD : |v| ≤ |h| * D := by
      rw [hv, abs_mul, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (d.abs_apply_le x) hpt hp.le (norm_nonneg d))
        (abs_nonneg h)
    have hv1 : |v| ≤ D := hvD.trans (mul_le_of_le_one_left hD hh)
    have hu : |p' - p| ≤ 2 * E := (abs_sub _ _).trans (by
      rw [abs_of_pos hp, abs_of_pos hp']; linarith)
    have hsq : (p' - p) ^ 2 ≤ D ^ 2 * h ^ 2 + (2 * E + D) * |e x| := by
      have e1 : (p' - p) ^ 2 = v ^ 2 + e x * ((p' - p) + v) := by rw [he]; ring
      have e2 : v ^ 2 ≤ D ^ 2 * h ^ 2 := by
        rw [← sq_abs v, ← sq_abs h, ← mul_pow, mul_comm D]
        exact pow_le_pow_left₀ (abs_nonneg _) hvD 2
      have e3 : e x * ((p' - p) + v) ≤ |e x| * (2 * E + D) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hu hv1)) (abs_nonneg _)
      linarith
    have e4 : Z r x - Z t x - h * d x
        = (Z r x - Z t x - (p' - p) * exp (-Z t x)) + e x * exp (-Z t x) := by
      have : p * exp (-Z t x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [he]
      linear_combination (h * d x) * this
    have e5 : |e x * exp (-Z t x)| ≤ E * |e x| := by
      rw [abs_mul, Real.abs_exp, mul_comm]; exact mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
    rw [e4]
    refine (abs_add_le _ _).trans ((add_le_add (h3.trans
      (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)) e5).trans_eq ?_)
    simp only [K]; ring
  -- integration
  have i := fun (Z : Bb (S × A)) ↦ (Z.isBdd.integral_kernel (M.policyB Y)).integrable ν
  have ia := fun (Z : Bb (S × A)) s ↦ (Z.isBdd.section_right s).integrable (M.policyB Y s)
  have e6 : ∫ s, ∫ a, Z r (s, a) ∂M.policyB Y s ∂ν - ∫ s, ∫ a, Z t (s, a) ∂M.policyB Y s ∂ν
      - h • ∫ s, ∫ a, d (s, a) ∂M.policyB Y s ∂ν
      = ∫ s, ∫ a, (Z r - Z t - h • d) (s, a) ∂M.policyB Y s ∂ν := by
    have i1 : Integrable (fun s ↦ ∫ a, Z r (s, a) ∂M.policyB Y s
      - ∫ a, Z t (s, a) ∂M.policyB Y s) ν := (i _).sub (i _)
    rw [smul_eq_mul, ← integral_const_mul, ← integral_sub (i _) (i _),
      ← integral_sub i1 ((i _).const_mul _)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have i2 : Integrable (fun a ↦ Z r (s, a) - Z t (s, a)) (M.policyB Y s) := (ia _ s).sub (ia _ s)
    simp only [Bb.sub_apply, Bb.smul_apply]
    rw [integral_sub i2 ((ia _ s).const_mul _), integral_sub (ia _ s) (ia _ s), integral_const_mul]
  rw [e6]
  refine abs_integral_le_of_bdd fun s ↦ ?_
  have ie := (be.isL1 (μ := M.μ)).1 s
  have bea : IsBdd fun x ↦ |e x| := ⟨be.1.abs, be.2.imp fun _ h x ↦ (abs_abs _).trans_le (h x)⟩
  have ie' := (bea.section_right s).integrable (M.policyB Y s)
  calc |∫ a, (Z r - Z t - h • d) (s, a) ∂M.policyB Y s|
      ≤ ∫ a, |(Z r - Z t - h • d) (s, a)| ∂M.policyB Y s := abs_integral_le_integral_abs
    _ ≤ ∫ a, (exp (2 * L) * D ^ 2 * h ^ 2 + K * |e (s, a)|) ∂M.policyB Y s :=
        integral_mono (ia _ s).abs ((integrable_const _).add (ie'.const_mul K)) fun a ↦ key (s, a)
    _ = exp (2 * L) * D ^ 2 * h ^ 2 + K * ∫ a, |e (s, a)| ∂M.policyB Y s := by
        rw [integral_add (integrable_const _) (ie'.const_mul K), integral_const, integral_const_mul,
          probReal_univ, one_smul]
    _ ≤ exp (2 * L) * D ^ 2 * h ^ 2 + K * (P * ‖toKerL1 M.μ e‖) := by
        gcongr
        exact (hP s _ ie.abs fun a ↦ abs_nonneg _).trans
          (mul_le_mul_of_nonneg_left (integral_abs_le_norm be.isL1 s) hP0)
    _ = _ := by ring

/-- `KL(κ | 𝛑(Z)) = KL(κ | μ) - ∫ Z dκ` for `Z = ln (d𝛑(Z)/dμ)`, where `μ = 𝛑(0)`. -/
lemma toReal_klDiv_normalised {κ : Kernel S A} [IsMarkovKernel κ] (hκ : M.MemPiMu κ)
    {Z : Bb (S × A)} (hZ : M.Normalised Z) (s : S) : (klDiv (κ s) (M.policyB Z s)).toReal
      = (klDiv (κ s) (M.policyB 0 s)).toReal - ∫ a, Z (s, a) ∂κ s := by
  have h := toReal_klDiv_policyB_add hκ 0 Z s
  rw [integral_exp_policyB, zero_add, hZ s] at h
  simpa using h

end Derivative

/-! ### The error term -/

section Error

variable {κ : Kernel S A} [IsMarkovKernel κ] {Z q φ : Bb (S × A)} {F : Bb S}

/-- The field of the approximate flow, integrated against a policy `κ ∈ Π_μ`. -/
lemma integral_centred (hκ : M.MemPiMu κ) (hZ : M.Normalised Z)
    (hφ : ∀ x, φ x = M.Q (M.V (M.policyB Z)) x - q x + F x.1) (s : S) :
    ∫ a, M.centred q Z (s, a) ∂κ s = M.gap M.τ κ (M.policyB Z) s
      - M.τ * (klDiv (κ s) (M.policyB Z s)).toReal
      + (∫ a, φ (s, a) ∂M.policyB Z s - ∫ a, φ (s, a) ∂κ s) := by
  have iq := (q.isBdd.section_right s).integrable (M.policyB Z s)
  have iZ := (Z.isBdd.section_right s).integrable (M.policyB Z s)
  have iφ := fun (ν : Measure A) [IsFiniteMeasure ν] ↦ (φ.isBdd.section_right s).integrable ν
  have iQ := ((M.QB (M.valueB Z)).isBdd.section_right s).integrable (M.policyB Z s)
  have iqZ : Integrable (fun a ↦ q (s, a) + M.τ * Z (s, a)) (M.policyB Z s) :=
    iq.add (iZ.const_mul _)
  have h1 : ∫ a, φ (s, a) ∂M.policyB Z s
      = M.V (M.policyB Z) s - ∫ a, (q (s, a) + M.τ * Z (s, a)) ∂M.policyB Z s + F s := by
    have h2 := V_eq_integral hZ s
    have iQZ : Integrable (fun a ↦ M.QB (M.valueB Z) (s, a) + M.τ * Z (s, a)) (M.policyB Z s) :=
      iQ.add (iZ.const_mul _)
    have h3 : ∀ a, φ (s, a) = (M.QB (M.valueB Z) (s, a) + M.τ * Z (s, a))
        - (q (s, a) + M.τ * Z (s, a)) + F s := fun a ↦ by
      rw [hφ]; change M.QB (M.valueB Z) (s, a) - _ + _ = _; ring
    have i1 : Integrable (fun a ↦ (M.QB (M.valueB Z) (s, a) + M.τ * Z (s, a))
        - (q (s, a) + M.τ * Z (s, a))) (M.policyB Z s) := iQZ.sub iqZ
    simp_rw [h3]
    rw [integral_add i1 (integrable_const _), integral_sub iQZ iqZ, ← h2, integral_const,
      probReal_univ, one_smul]
    rfl
  have h4 : ∀ a, M.centred q Z (s, a)
      = M.gradB Z (s, a) - φ (s, a) + ∫ a, φ (s, a) ∂M.policyB Z s := fun a ↦ by
    rw [h1, hφ, hZ.gradB_eq]
    change q (s, a) + M.τ * Z (s, a) - _ = M.QB (M.valueB Z) (s, a) + M.τ * Z (s, a)
      - M.V (M.policyB Z) s - (M.QB (M.valueB Z) (s, a) - q (s, a) + F s) + _
    ring
  have ig := ((M.gradB Z).isBdd.section_right s).integrable (κ s)
  have i2 : Integrable (fun a ↦ M.gradB Z (s, a) - φ (s, a)) (κ s) := ig.sub (iφ _)
  simp_rw [h4]
  rw [integral_add i2 (integrable_const _), integral_sub ig (iφ _), M.integral_gradB Z hκ,
    integral_const, probReal_univ, one_smul, gap]
  ring

/-- The error term is controlled by the `L¹` norm with respect to the reference measure. -/
lemma integral_error_le {π πref : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πref]
    {ν ρref : Measure S} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρref] {C : ℝ} (hC : 0 ≤ C)
    (h1 : ν ≤ ENNReal.ofReal C • ρref) (h2 : ν ⊗ₘ κ ≤ ENNReal.ofReal C • (ρref ⊗ₘ πref))
    (φ : Bb (S × A)) : ∫ s, (∫ a, φ (s, a) ∂π s - ∫ a, φ (s, a) ∂κ s) ∂ν
      ≤ 2 * C * l1Err ρref π πref φ := by
  have hb : IsBdd fun x ↦ |φ x| :=
    ⟨φ.isBdd.1.abs, ‖φ‖, fun x ↦ (abs_abs _).trans_le (φ.abs_apply_le x)⟩
  have i1 := (hb.integral_kernel π).integrable ν
  have i2 := (hb.integral_kernel κ).integrable ν
  have h3 : ∫ s, ∫ a, |φ (s, a)| ∂π s ∂ν ≤ C * ∫ s, ∫ a, |φ (s, a)| ∂π s ∂ρref := by
    have := integral_mono_measure h1 (f := fun s ↦ ∫ a, |φ (s, a)| ∂π s)
      (.of_forall fun s ↦ integral_nonneg fun a ↦ abs_nonneg _)
      (((hb.integral_kernel π).integrable _).smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] at this
  have h4 : ∫ s, ∫ a, |φ (s, a)| ∂κ s ∂ν ≤ C * ∫ s, ∫ a, |φ (s, a)| ∂πref s ∂ρref := by
    have := integral_mono_measure h2 (f := fun x ↦ |φ x|) (.of_forall fun s ↦ abs_nonneg _)
      ((hb.integrable _).smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul, Measure.integral_compProd
      (hb.integrable _), Measure.integral_compProd (hb.integrable _)] at this
  calc ∫ s, (∫ a, φ (s, a) ∂π s - ∫ a, φ (s, a) ∂κ s) ∂ν
      ≤ ∫ s, (∫ a, |φ (s, a)| ∂π s + ∫ a, |φ (s, a)| ∂κ s) ∂ν := by
        refine integral_mono (((φ.isBdd.integral_kernel π).sub
          (φ.isBdd.integral_kernel κ)).integrable ν) (i1.add i2) fun s ↦ ?_
        have h5 := abs_integral_le_integral_abs (μ := π s) (f := fun a ↦ φ (s, a))
        have h6 := abs_integral_le_integral_abs (μ := κ s) (f := fun a ↦ φ (s, a))
        simp only
        linarith [le_of_abs_le h5, neg_le_of_abs_le h6]
    _ ≤ _ := by
        rw [integral_add i1 i2]
        linarith [l1Err_eq ρref π πref φ.isBdd,
          congrArg (C * ·) (l1Err_eq ρref π πref φ.isBdd)]

end Error

/-! ### The comparison theorem -/

section Flow

variable {Q : ℝ → Bb (S × A)} {κ : ℝ → Kernel S A} [∀ t, IsMarkovKernel (κ t)] {T B : ℝ}

/-- Along an approximate flow with bounded log-densities, the value function is continuous. -/
lemma IsApproxFRFlow.continuousOn_V (hκ : M.IsApproxFRFlow (Icc 0 T) Q κ)
    (hQ : ∀ t ∈ Icc 0 T, ‖Q t‖ ≤ B) (ρ : Measure S) [IsProbabilityMeasure ρ] :
    ContinuousOn (fun t ↦ ∫ s, M.V (κ t) s ∂ρ) (Icc 0 T) := by
  obtain ⟨L, hL⟩ := hκ.exists_bound hQ
  intro t ht
  obtain ⟨Z, hZ, -, hZL⟩ := hL t ht
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hκ.continuousOn t ht)).const_mul
    (1 / (1 - M.γ) * (‖M.gradB Z‖ + M.τ * (2 * L)))
  rw [mul_zero] at h1
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1)
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨Z', hZ', -, hZL'⟩ := hL r hr
  rw [← integral_sub ((isBdd_V (hκ.memPiMu r hr)).integrable _)
    ((isBdd_V (hκ.memPiMu t ht)).integrable _)]
  refine abs_integral_le_of_bdd fun s ↦ ?_
  rw [V_congr hZ, V_congr hZ', hZ, hZ', mul_assoc]
  exact abs_V_sub_le_kerDens hZL' hZL le_rfl s

/-- Theorem 2.10 with a general policy `κs ∈ Π_μ` in place of `π^*_τ`, and with the concentrability
coefficient expressed by inequalities between measures. -/
theorem IsApproxFRFlow.min_V_sub_le (hκ : M.IsApproxFRFlow (Icc 0 T) Q κ)
    (hQ : ∀ t ∈ Icc 0 T, ‖Q t‖ ≤ B) (hT : 0 < T) {κs : Kernel S A} [IsMarkovKernel κs]
    (hκs : M.MemPiMu κs) {ρ ρref : Measure S} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρref]
    {πref : Kernel S A} [IsMarkovKernel πref] {C : ℝ} (hC : 0 ≤ C)
    (h1 : M.occ κs ρ ≤ ENNReal.ofReal C • ρref)
    (h2 : M.occ κs ρ ⊗ₘ κs ≤ ENNReal.ofReal C • (ρref ⊗ₘ πref)) (F : ℝ → Bb S)
    (hint : IntervalIntegrable (fun r ↦ exp (M.τ * r) * l1Err ρref (κ r) πref
      fun x ↦ M.Q (M.V (κ r)) x - Q r x + F r x.1) volume 0 T) :
    ∃ r ∈ Icc 0 T, (∀ r' ∈ Icc 0 T, ∫ s, M.V (κ r) s ∂ρ ≤ ∫ s, M.V (κ r') s ∂ρ) ∧
      ∫ s, M.V (κ r) s ∂ρ - ∫ s, M.V κs s ∂ρ ≤ M.τ / ((1 - M.γ) * (exp (M.τ * T) - 1))
        * (∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂M.occ κs ρ
          + 2 * C * ∫ r in 0..T, exp (M.τ * r) * l1Err ρref (κ r) πref
              fun x ↦ M.Q (M.V (κ r)) x - Q r x + F r x.1) := by
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le)
    (hκ.continuousOn_V hQ ρ)
  have hmin' : ∀ r' ∈ Icc 0 T, ∫ s, M.V (κ r₀) s ∂ρ ≤ ∫ s, M.V (κ r') s ∂ρ :=
    fun r' hr' ↦ hmin hr'
  refine ⟨r₀, hr₀, hmin', ?_⟩
  set δ := ∫ s, M.V (κ r₀) s ∂ρ - ∫ s, M.V κs s ∂ρ
  set err : ℝ → ℝ := fun r ↦ l1Err ρref (κ r) πref
    fun x ↦ M.Q (M.V (κ r)) x - Q r x + F r x.1
  obtain ⟨L, hL⟩ := hκ.exists_bound hQ
  choose! Z hZ hN hZL using hL
  obtain ⟨Y, hY⟩ := M.memPiMu_iff_exists_policyB.1 hκs
  have he : EqOn (fun r ↦ toKerL1 M.μ (M.dens (Z r))) (fun r ↦ M.kerDens (κ r)) (Icc 0 T) :=
    fun r hr ↦ by simp only [hZ r hr, kerDens_policyB]
  -- the divergence from `κs`
  set ν := M.occ κs ρ
  let y : ℝ → ℝ := fun r ↦ ∫ s, (klDiv (κs s) (M.policyB (Z r) s)).toReal ∂ν
  have hy : EqOn y (fun r ↦ ∫ s, (klDiv (κs s) (M.policyB 0 s)).toReal ∂ν
      - ∫ s, ∫ a, Z r (s, a) ∂M.policyB Y s ∂ν) (Icc 0 T) := fun r hr ↦ by
    simp only [y]
    rw [← hY, ← integral_sub ((klDiv_policy hκs (M.memPiMu_policyB 0)).2.integrable _)
      (((Z r).isBdd.integral_kernel κs).integrable _)]
    exact integral_congr_ae (.of_forall fun s ↦ toReal_klDiv_normalised hκs (hN r hr) s)
  have hyc : ContinuousOn y (Icc 0 T) := (continuousOn_const.sub
    (continuousOn_integral_log hN hZL (hκ.continuousOn.congr he) Y ν)).congr hy
  have hyd : ∀ t ∈ Ioc 0 T, ∃ y', HasDerivWithinAt y y' (Icc 0 T) t ∧
      y' ≤ -(1 - M.γ) * δ - M.τ * y t + 2 * C * err t := fun t ht ↦ by
    have ht' := Ioc_subset_Icc_self ht
    have hd := hκ.hasDerivWithinAt t ht' ht.1
    rw [hZ t ht', approxField_policyB (hN t ht')] at hd
    let d : Bb (S × A) := .mk (fun x ↦ -M.centred (Q t) (Z t) x)
      (by simpa using (isBdd_centred (M := M) (Q t) (Z t)).const_mul (-1))
    have h3 := ((hasDerivWithinAt_integral_log (d := d) ht' hN hZL (hd.congr he (he ht'))
      Y ν).const_sub (∫ s, (klDiv (κs s) (M.policyB 0 s)).toReal ∂ν)).congr hy (hy ht')
    refine ⟨_, h3, ?_⟩
    have hπ := M.memPiMu_policyB (Z t)
    let φ : Bb (S × A) := .mk (fun x ↦ M.Q (M.V (M.policyB (Z t))) x - Q t x + F t x.1)
      (((isBdd_Q (isBdd_V hπ)).sub (Q t).isBdd).add ((F t).isBdd.comp measurable_fst))
    have h4 : err t = l1Err ρref (M.policyB (Z t)) πref φ := by
      simp only [err]; rw [V_congr (hZ t ht'), hZ t ht']; rfl
    have h5 := integral_error_le (π := M.policyB (Z t)) hC h1 h2 φ
    have i1 := (isBdd_gap hκs hπ M.τ).integrable ν
    have i2 := ((klDiv_policy hκs hπ).2.const_mul M.τ).integrable ν
    have i3 := ((φ.isBdd.integral_kernel (M.policyB (Z t))).sub
      (φ.isBdd.integral_kernel κs)).integrable ν
    have i4 : Integrable (fun s ↦ M.gap M.τ κs (M.policyB (Z t)) s
      - M.τ * (klDiv (κs s) (M.policyB (Z t) s)).toReal) ν := i1.sub i2
    have h6 : -∫ s, ∫ a, d (s, a) ∂M.policyB Y s ∂ν
        = ∫ s, (M.gap M.τ κs (M.policyB (Z t)) s
          - M.τ * (klDiv (κs s) (M.policyB (Z t) s)).toReal
          + (∫ a, φ (s, a) ∂M.policyB (Z t) s - ∫ a, φ (s, a) ∂κs s)) ∂ν := by
      rw [← hY, ← integral_neg]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only
      rw [← integral_centred hκs (hN t ht') (φ := φ) (q := Q t) (F := F t) (fun x ↦ rfl) s,
        ← integral_neg]
      exact integral_congr_ae (.of_forall fun a ↦ neg_neg _)
    rw [h6, integral_add i4 i3, integral_sub i1 i2, integral_gap hκs hπ, integral_const_mul, h4]
    have h7 := hmin' t ht'
    rw [V_congr (hZ t ht')] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 hγ.le
    simp only [δ, y]
    linarith
  -- integration of the differential inequality
  let g : ℝ → ℝ := fun r ↦ exp (M.τ * r) * y r + (1 - M.γ) * δ * ((exp (M.τ * r) - 1) / M.τ)
  have hexp : ∀ r, HasDerivAt (fun r ↦ exp (M.τ * r)) (exp (M.τ * r) * M.τ) r := fun r ↦ by
    simpa using ((hasDerivAt_id r).const_mul M.τ).exp
  choose! y' hy' hyle using hyd
  have h3 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g)
    (g' := fun r ↦ exp (M.τ * r) * M.τ * y r + exp (M.τ * r) * y' r
      + (1 - M.γ) * δ * (exp (M.τ * r) * M.τ / M.τ))
    (φ := fun r ↦ 2 * C * (exp (M.τ * r) * err r)) hT.le
    ((ContinuousOn.mul (by fun_prop) hyc).add (by fun_prop)) (fun r hr ↦ ?_)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 (hint.const_mul _)) (fun r hr ↦ ?_)
  · rw [intervalIntegral.integral_const_mul] at h3
    have h4 : 0 ≤ exp (M.τ * T) * y T :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun s ↦ ENNReal.toReal_nonneg)
    have h5 : g 0 = ∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂ν := by
      simp only [g, y]; rw [hZ 0 ⟨le_rfl, hT.le⟩]; simp
    have h6 : 0 < exp (M.τ * T) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
    rw [h5] at h3
    simp only [g] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h7 : (1 - M.γ) * δ * ((exp (M.τ * T) - 1) / M.τ)
        ≤ ∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂ν + 2 * C * ∫ r in 0..T, exp (M.τ * r) * err r := by
      linarith
    rw [mul_div_assoc', div_le_iff₀ hτ] at h7
    linarith
  · have h4 := (hy' r (Ioo_subset_Ioc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    exact (((hexp r).mul h4).add ((((hexp r).sub_const 1).div_const M.τ).const_mul
      ((1 - M.γ) * δ))).hasDerivWithinAt
  · have h4 := mul_le_mul_of_nonneg_left (hyle r (Ioo_subset_Ioc_self hr))
      (Real.exp_pos (M.τ * r)).le
    rw [mul_div_cancel_right₀ _ hτ.ne']
    linarith

/-- **Theorem 2.10** (stability of the Fisher–Rao flow). Let `π = κ ∈ C([0, ∞); Π_μ)` solve the
approximate Fisher–Rao flow (2.11) with functions `Q_r ∈ B_b(S × A)` which are bounded uniformly in
`r ∈ [0, t]`, and let `π^*_τ(da | s) = exp (-(Q^*_τ(s, a) - V^*_τ(s)) / τ) μ(da)`. Let
`ρ_ref ∈ 𝒫(S)` and `π_ref ∈ 𝒫(A | S)` be such that `d^{π^*_τ}_ρ ≪ ρ_ref` and `μ ≪ π_ref(· | s)` for
all `s`, and let `C ∈ ℝ` be an upper bound for the concentrability coefficient
`‖dd^{π^*_τ}_ρ / dρ_ref‖_{L^∞(ρ_ref)}
  + ‖d(d^{π^*_τ}_ρ ⊗ π^*_τ) / d(ρ_ref ⊗ π_ref)‖_{L^∞(ρ_ref ⊗ π_ref)}`.
Then for all `ρ ∈ 𝒫(S)`, `t > 0` and `F : [0, ∞) → B_b(S)`, the minimum of `r ↦ V^{π_r}_τ(ρ)` on
`[0, t]` is attained, and
`min_{r ∈ [0, t]} V^{π_r}_τ(ρ) - V^*_τ(ρ)
  ≤ τ / ((1 - γ) (e^{τt} - 1)) (∫ KL(π^*_τ | π_0) dd^{π^*_τ}_ρ
  + 2 C ∫_0^t e^{τr} ‖Q^{π_r}_τ - Q_r + F_r‖_{L¹(ρ_ref ⊗ (π_r + π_ref) / 2)} dr)`,
provided that the integral with respect to `r` exists. -/
theorem stability [MeasurableSpace.CountablyGenerated A] (hκ : M.IsApproxFRFlow (Ici 0) Q κ)
    {t : ℝ} (ht : 0 < t) (hQ : ∀ r ∈ Icc 0 t, ‖Q r‖ ≤ B) {κs : Kernel S A} [IsMarkovKernel κs]
    (hs : ∀ s, κs s = M.μ.withDensity fun a ↦
      ENNReal.ofReal (exp (-(M.Q M.optV (s, a) - M.optV s) / M.τ)))
    {ρ ρref : Measure S} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρref]
    {πref : Kernel S A} [IsMarkovKernel πref] (hρ : M.occ κs ρ ≪ ρref) (hπ : ∀ s, M.μ ≪ πref s)
    {C : ℝ} (hC : essSup ((M.occ κs ρ).rnDeriv ρref) ρref
      + essSup ((M.occ κs ρ ⊗ₘ κs).rnDeriv (ρref ⊗ₘ πref)) (ρref ⊗ₘ πref) ≤ ENNReal.ofReal C)
    (F : ℝ → Bb S) (hint : IntervalIntegrable (fun r ↦ exp (M.τ * r) * l1Err ρref (κ r) πref
      fun x ↦ M.Q (M.V (κ r)) x - Q r x + F r x.1) volume 0 t) :
    ∃ r ∈ Icc 0 t, (∀ r' ∈ Icc 0 t, ∫ s, M.V (κ r) s ∂ρ ≤ ∫ s, M.V (κ r') s ∂ρ) ∧
      ∫ s, M.V (κ r) s ∂ρ - ∫ s, M.optV s ∂ρ ≤ M.τ / ((1 - M.γ) * (exp (M.τ * t) - 1))
        * (∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂M.occ κs ρ
          + 2 * C * ∫ r in 0..t, exp (M.τ * r) * l1Err ρref (κ r) πref
              fun x ↦ M.Q (M.V (κ r)) x - Q r x + F r x.1) := by
  obtain ⟨hκs, hVs⟩ := optimal_spec hs
  have hac : M.occ κs ρ ⊗ₘ κs ≪ ρref ⊗ₘ πref := by
    obtain ⟨f, hf⟩ := id hκs
    exact hρ.compProd (.of_forall fun s ↦ (hf.absolutelyContinuous s).trans (hπ s))
  have h1 := le_smul_of_essSup_rnDeriv_le hρ (le_self_add.trans hC)
  have h2 := le_smul_of_essSup_rnDeriv_le hac (le_add_self.trans hC)
  have hC0 : 0 ≤ C := by
    by_contra! h
    rw [ENNReal.ofReal_of_nonpos h.le, zero_smul] at h1
    exact (IsProbabilityMeasure.ne_zero (M.occ κs ρ)) (le_antisymm h1 (Measure.zero_le _))
  rw [← hVs]
  exact (hκ.mono Icc_subset_Ici_self).min_V_sub_le hQ ht hκs hC0 h1 h2 F hint

end Flow

end RegMDP

end FisherRaoMDP
