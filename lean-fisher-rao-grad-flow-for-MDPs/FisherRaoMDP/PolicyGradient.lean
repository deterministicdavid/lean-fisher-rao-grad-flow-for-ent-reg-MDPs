module

public import FisherRaoMDP.LogDensityBound
public import FisherRaoMDP.OccupancyLipschitz
public import FisherRaoMDP.ThreePoint

/-!
# The policy gradient formula

* `mixKernel ε κ κ'`: the policy `(1 - ε) κ + ε κ'` for `ε ∈ [0, 1]`.
* `RegMDP.policy_gradient`: Proposition A.1 of the paper, the derivative of `V^π_τ(ρ)` in the
  direction `π' - π`, for `π, π' ∈ Π_μ`.
* `RegMDP.policy_gradient_density`: the same formula relative to a reference measure `ν ∈ 𝒫(S)` with
  `d^π_ρ ≪ ν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open Real (exp log)
open scoped ENNReal NNReal Topology unitInterval

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- The policy `(1 - ε) κ + ε κ'`, for `ε ∈ [0, 1]`. -/
def mixKernel (ε : I) (κ κ' : Kernel S A) : Kernel S A where
  toFun s := ENNReal.ofReal (1 - ε) • κ s + ENNReal.ofReal ε • κ' s
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact ((κ.measurable_coe hB).const_mul _).add ((κ'.measurable_coe hB).const_mul _)

lemma mixKernel_apply (ε : I) (κ κ' : Kernel S A) (s : S) :
    mixKernel ε κ κ' s = ENNReal.ofReal (1 - ε) • κ s + ENNReal.ofReal ε • κ' s := rfl

instance (ε : I) (κ κ' : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κ'] :
    IsMarkovKernel (mixKernel ε κ κ') := ⟨fun s ↦ ⟨by
  rw [mixKernel_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.2 ε.2.2) ε.2.1, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

lemma integral_mixKernel (ε : I) (κ κ' : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κ']
    {w : A → ℝ} (hw : IsBdd w) (s : S) :
    ∫ a, w a ∂mixKernel ε κ κ' s = (1 - ε) * ∫ a, w a ∂κ s + ε * ∫ a, w a ∂κ' s := by
  rw [mixKernel_apply, integral_add_measure
    ((hw.integrable _).smul_measure ENNReal.ofReal_ne_top)
    ((hw.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 ε.2.2),
    ENNReal.toReal_ofReal ε.2.1, smul_eq_mul, smul_eq_mul]

namespace RegMDP

variable {M : RegMDP S A} {κ κ' : Kernel S A} [IsMarkovKernel κ] [IsMarkovKernel κ']

/-- `(1 - ε) 𝛑(Z) + ε 𝛑(Z') = 𝛑(Y)` with `‖Y - Z‖ = O(ε)`, for normalised `Z` and `Z'`. -/
lemma exists_mixKernel_eq {Z Z' : Bb (S × A)} (hZ : M.Normalised Z) (hZ' : M.Normalised Z')
    (ε : I) : ∃ Y, mixKernel ε (M.policyB Z) (M.policyB Z') = M.policyB Y ∧
      ‖Y - Z‖ ≤ ε * exp ‖Z' - Z‖ := by
  let a : ℝ≥0 := Real.toNNReal (1 - ε)
  let b : ℝ≥0 := Real.toNNReal ε
  have ha : (a : ℝ) = 1 - ε := Real.coe_toNNReal _ (sub_nonneg.2 ε.2.2)
  have hb : (b : ℝ) = ε := Real.coe_toNNReal _ ε.2.1
  have hab : a + b = 1 := by ext; rw [NNReal.coe_add, ha, hb]; simp
  have hY := isBdd_log_mix Z.isBdd Z'.isBdd hab
  refine ⟨.mk _ hY, Kernel.ext fun s ↦ ?_, Bb.norm_le (mul_nonneg ε.2.1 (Real.exp_pos _).le)
    fun x ↦ ?_⟩
  · rw [(M.isGibbs_policyB _).2 s, mixKernel_apply, (M.isGibbs_policyB Z).2 s,
      (M.isGibbs_policyB Z').2 s]
    exact mix_tilted (Z.isBdd.section_right s) (Z'.isBdd.section_right s) (hZ s) (hZ' s) hab
  · have hd : |Z' x - Z x| ≤ ‖Z' - Z‖ := (Z' - Z).abs_apply_le x
    have h1 : a * exp (Z x) + b * exp (Z' x) = exp (Z x) * (a + b * exp (Z' x - Z x)) := by
      rw [Real.exp_sub]; field_simp
    have h2 : (0 : ℝ) < a * exp (Z x) + b * exp (Z' x) := by
      have h3 := Real.exp_pos (Z x)
      have h4 := Real.exp_pos (Z' x)
      rcases ε.2.1.eq_or_lt with h0 | h0
      · rw [ha, hb, ← h0]; simpa using h3
      · exact add_pos_of_nonneg_of_pos (mul_nonneg a.2 h3.le) (mul_pos (hb ▸ h0) h4)
    have h3 : (0 : ℝ) < a + b * exp (Z' x - Z x) :=
      (mul_pos_iff_of_pos_left (Real.exp_pos (Z x))).1 (h1 ▸ h2)
    rw [Bb.sub_apply, Bb.mk_apply, h1, Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp,
      add_sub_cancel_left, ← hb]
    exact abs_log_mix_le a.2 b.2 (by exact_mod_cast hab) hd

lemma memPiMu_mixKernel (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (ε : I) :
    M.MemPiMu (mixKernel ε κ κ') := by
  obtain ⟨Z, rfl, hZ⟩ := hκ.exists_normalised
  obtain ⟨Z', rfl, hZ'⟩ := hκ'.exists_normalised
  obtain ⟨Y, hY, -⟩ := exists_mixKernel_eq hZ hZ' ε
  exact hY ▸ M.memPiMu_policyB Y

/-- The difference quotient of `ε ↦ V^{(1 - ε) π + ε π'}_τ(ρ)` at `0` converges with rate `O(ε)`. -/
lemma exists_policy_gradient_bound (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (ρ : Measure S)
    [IsProbabilityMeasure ρ] : ∃ K, ∀ ε : I, 0 < ε →
      |(∫ s, M.V (mixKernel ε κ κ') s ∂ρ - ∫ s, M.V κ s ∂ρ) / ε
        - 1 / (1 - M.γ) * ∫ s, (∫ a, M.flatDeriv κ (s, a) ∂κ' s
          - ∫ a, M.flatDeriv κ (s, a) ∂κ s) ∂M.occ κ ρ| ≤ K * ε := by
  have hγ := M.one_sub_γ_pos
  have hγ0 := M.γ_nonneg
  have hτ := M.τ_pos
  obtain ⟨Z, rfl, hZ⟩ := hκ.exists_normalised
  obtain ⟨Z', rfl, hZ'⟩ := hκ'.exists_normalised
  set D := exp ‖Z' - Z‖
  have hD : 0 < D := Real.exp_pos _
  set g := M.gradB Z
  let h : S → ℝ := fun s ↦ ∫ a, g (s, a) ∂M.policyB Z' s
  have hh : IsBdd h := g.isBdd.integral_kernel _
  have hhC : ∀ s, |h s| ≤ ‖g‖ := fun s ↦ abs_integral_le_of_bdd fun a ↦ g.abs_apply_le _
  have e0 : ∀ s, ∫ a, M.flatDeriv (M.policyB Z) (s, a) ∂M.policyB Z' s
      - ∫ a, M.flatDeriv (M.policyB Z) (s, a) ∂M.policyB Z s = h s := fun s ↦ by
    rw [integral_flatDeriv_self (M.memPiMu_policyB Z), sub_zero,
      ← M.integral_gradB Z (M.memPiMu_policyB Z')]
  simp_rw [e0]
  refine ⟨1 / (1 - M.γ) * (M.γ / (1 - M.γ) * ‖g‖ * (2 * D) + M.τ * (20 * D ^ 2)),
    fun ε hε ↦ ?_⟩
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨Y, hY, hYZ⟩ := exists_mixKernel_eq hZ hZ' ε
  have hmem := memPiMu_mixKernel hκ hκ' ε
  have h1 := integral_gap hmem hκ ρ
  -- the integrand `gap` is `ε h + τ KL(π^ε | π)`
  have h2 : ∀ s, M.gap M.τ (mixKernel ε (M.policyB Z) (M.policyB Z')) (M.policyB Z) s
      = ε * h s + M.τ * (klDiv (M.policyB Y s) (M.policyB Z s)).toReal := fun s ↦ by
    rw [gap, ← M.integral_gradB Z hmem, integral_mixKernel ε _ _ (g.isBdd.section_right s),
      M.integral_gradB_self, mul_zero, zero_add, hY]
  have h3 : ∀ s, |(klDiv (M.policyB Y s) (M.policyB Z s)).toReal| ≤ 20 * (ε * D) ^ 2 := fun s ↦ by
    have e : M.policyB Y s = (M.policyB Z s).tilted fun a ↦ (Y - Z) (s, a) := by
      rw [← policyB_add, add_sub_cancel]
    rw [abs_of_nonneg ENNReal.toReal_nonneg, e]
    exact toReal_klDiv_tilted_le_sq' ((Y - Z).isBdd.section_right s).1
      fun a ↦ ((Y - Z).abs_apply_le _).trans hYZ
  have hKL := (klDiv_policy (M.memPiMu_policyB Y) hκ).2
  simp_rw [h2, hY] at h1
  rw [integral_add ((hh.const_mul _).integrable _) ((hKL.const_mul _).integrable _),
    integral_const_mul, integral_const_mul] at h1
  have h4 := abs_integral_le_of_bdd (μ := M.occ (M.policyB Y) ρ) h3
  have h5 := (abs_integral_occ_sub_le (M := M) Y Z ρ hh.1 hhC).trans
    (mul_le_mul_of_nonneg_left ((norm_kerDens_sub_le Y Z).trans
      (mul_le_mul_of_nonneg_left hYZ zero_le_two)) (by positivity))
  rw [V_congr hY]
  set x := ∫ s, h s ∂M.occ (M.policyB Y) ρ
  set y := ∫ s, h s ∂M.occ (M.policyB Z) ρ
  set k := ∫ s, (klDiv (M.policyB Y s) (M.policyB Z s)).toReal ∂M.occ (M.policyB Y) ρ
  have h6 : (∫ s, M.V (M.policyB Y) s ∂ρ - ∫ s, M.V (M.policyB Z) s ∂ρ) / ε - 1 / (1 - M.γ) * y
      = 1 / (1 - M.γ) * ((x - y) + M.τ * (k / ε)) := by
    have : ∫ s, M.V (M.policyB Y) s ∂ρ - ∫ s, M.V (M.policyB Z) s ∂ρ
        = 1 / (1 - M.γ) * (ε * x + M.τ * k) := by rw [h1]; field_simp
    rw [this]; field_simp; ring
  have h7 : |k / ε| ≤ 20 * D ^ 2 * ε := by
    rw [abs_div, abs_of_pos hε', div_le_iff₀ hε']; exact h4.trans_eq (by ring)
  rw [h6, abs_mul, abs_of_pos (one_div_pos.2 hγ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (one_div_pos.2 hγ).le
  rw [abs_mul, abs_of_pos hτ, add_mul]
  exact add_le_add (h5.trans_eq (by ring))
    ((mul_le_mul_of_nonneg_left h7 hτ.le).trans_eq (by ring))

/-- **Proposition A.1** (policy gradient). For `ρ ∈ 𝒫(S)` and `π, π' ∈ Π_μ`,
`lim_{ε ↘ 0} (V^{(1 - ε) π + ε π'}_τ(ρ) - V^π_τ(ρ)) / ε
  = (1 - γ)⁻¹ ∫∫ (Q^π_τ + τ ln (dπ/dμ) - V^π_τ)(s, a) (π' - π)(da | s) d^π_ρ(ds)`. -/
theorem policy_gradient (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (ρ : Measure S)
    [IsProbabilityMeasure ρ] :
    Tendsto (fun ε : I ↦ (∫ s, M.V (mixKernel ε κ κ') s ∂ρ - ∫ s, M.V κ s ∂ρ) / ε) (𝓝[>] 0)
      (𝓝 (1 / (1 - M.γ) * ∫ s, (∫ a, M.flatDeriv κ (s, a) ∂κ' s
        - ∫ a, M.flatDeriv κ (s, a) ∂κ s) ∂M.occ κ ρ)) := by
  obtain ⟨K, hK⟩ := exists_policy_gradient_bound hκ hκ' ρ
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ hK ε hε) ?_)
  have : Continuous fun ε : I ↦ K * (ε : ℝ) := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Proposition A.1**, relative to a reference measure. If `ν ∈ 𝒫(S)` and `d^π_ρ ≪ ν`, then the
limit is `⟨δV^π_τ(ρ)/δπ |_ν, π' - π⟩_ν`, where `⟨Z, m⟩_ν = (1 - γ)⁻¹ ∫∫ Z(s, a) m(da | s) ν(ds)`
and `δV^π_τ(ρ)/δπ |_ν (s, a) = (Q^π_τ + τ ln (dπ/dμ) - V^π_τ)(s, a) (dd^π_ρ/dν)(s)`. -/
theorem policy_gradient_density (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (ρ ν : Measure S)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] (hν : M.occ κ ρ ≪ ν) :
    Tendsto (fun ε : I ↦ (∫ s, M.V (mixKernel ε κ κ') s ∂ρ - ∫ s, M.V κ s ∂ρ) / ε) (𝓝[>] 0)
      (𝓝 (1 / (1 - M.γ) * ∫ s,
        (∫ a, M.flatDeriv κ (s, a) * ((M.occ κ ρ).rnDeriv ν s).toReal ∂κ' s
          - ∫ a, M.flatDeriv κ (s, a) * ((M.occ κ ρ).rnDeriv ν s).toReal ∂κ s) ∂ν)) := by
  convert policy_gradient hκ hκ' ρ using 3
  rw [← integral_rnDeriv_smul hν]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [integral_mul_const, smul_eq_mul]
  ring

end RegMDP

/-- The filter in `policy_gradient` is not trivial, so that the limit is unique. -/
example : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩

end FisherRaoMDP
