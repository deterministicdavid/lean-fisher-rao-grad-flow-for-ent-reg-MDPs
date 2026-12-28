module

public import FisherRaoMDP.FisherRaoFlow

/-!
# The Fisher–Rao flow: uniqueness and convergence

* `RegMDP.IsFRFlow.exists_bound`: along a solution of the Fisher–Rao flow (2.9) on `[0, T]`, the
  log-densities `ln (dπ_t/dμ)` are bounded uniformly in `t`.
* `RegMDP.IsFRFlow.exists_mdFlow`: Lemma 2.4 (2) of the paper. A solution of the Fisher–Rao flow is
  given by a solution `Z` of the mirror descent flow, and `Z_t = ln (dπ_t/dμ)` almost everywhere.
* `RegMDP.exists_unique_frFlow`: the second part of Theorem 2.7 of the paper.
* `RegMDP.linear_convergence_frFlow`: Theorem 2.8 of the paper for the Fisher–Rao flow.

Since a solution `t ↦ π_t` is only assumed to be `C¹` in the norm `sup_s ‖·‖`, neither
`V^{π_t}_τ` nor `ln (dπ_t/dμ)` is known in advance to be locally bounded in `t`. The bounds are
obtained in three steps: `V^{π_t}_τ` is locally bounded, because a large value of `V^{π_t}_τ` and a
bounded velocity force `π_t` to concentrate on a set of small `μ`-measure (`V_le_of_close`); then
`ln (dπ_t/dμ)` is bounded from above; and then from below. On policies with bounded log-densities
the field is Lipschitz, and uniqueness follows from Grönwall's inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {f' : E} {a b t : ℝ} (h : HasDerivWithinAt f f' (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

namespace RegMDP

variable {M : RegMDP S A}

lemma MemPiMu.exists_normalised {κ : Kernel S A} (h : M.MemPiMu κ) :
    ∃ Z, κ = M.policyB Z ∧ M.Normalised Z := by
  obtain ⟨Z, rfl⟩ := M.memPiMu_iff_exists_policyB.1 h
  exact ⟨M.normalise Z, (policyB_normalise Z).symm, normalised_normalise Z⟩

/-! ### Boundedness of the value function -/

/-- If `𝛑(Z)` is close to `𝛑(Z₀)` and the Fisher–Rao field at `𝛑(Z)` has norm at most `C`, then
`V^{𝛑(Z)}_τ` is bounded from above in terms of `C` and `‖Z₀‖`. -/
lemma V_le_of_close {Z Z₀ : Bb (S × A)} (hZ : M.Normalised Z) (hZ₀ : M.Normalised Z₀) {C L₀ : ℝ}
    (hC : ‖M.frField (M.policyB Z)‖ ≤ C) (hL₀ : ‖Z₀‖ ≤ L₀)
    (hd : ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z₀)‖ ≤ 1 / 4) (s : S) :
    M.V (M.policyB Z) s
      ≤ 1 / (1 - M.γ) * (‖M.cB‖ + 1 + 8 * C + 2 * M.τ * (L₀ + 2)) := by
  by_contra! hs
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hL0 : 0 ≤ L₀ := (norm_nonneg _).trans hL₀
  have : Nonempty S := ⟨s⟩
  set v := M.valueB Z with hv
  have hbdd : BddAbove (range fun s ↦ v s) :=
    ⟨‖v‖, by rintro _ ⟨s, rfl⟩; exact le_of_abs_le (v.abs_apply_le s)⟩
  set m := ⨆ s, v s
  have hm : ∀ s, v s ≤ m := le_ciSup hbdd
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, m - 1 < v s₁ := exists_lt_of_lt_ciSup (sub_one_lt m)
  set K := (1 - M.γ) * m - ‖M.cB‖ - 1 with hKdef
  have hK : 8 * C + 2 * M.τ * (L₀ + 2) < K := by
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ hγ] at hs
    have := mul_le_mul_of_nonneg_left (hm s) hγ.le
    simp only [hv, valueB_apply] at this
    linarith
  have hτL : 0 < 2 * M.τ * (L₀ + 2) := by positivity
  have hK0 : 0 < K := by linarith
  -- at the state `s₁`, the flat derivative is at most `τ Z - K`
  have hg : ∀ a, M.gradB Z (s₁, a) ≤ M.τ * Z (s₁, a) - K := fun a ↦ by
    have h1 : ∫ s', v s' ∂M.P (s₁, a) ≤ m := by
      simpa using integral_mono (v.isBdd.integrable (M.P (s₁, a))) (integrable_const m) hm
    have h2 := mul_le_mul_of_nonneg_left h1 M.γ_nonneg
    have h3 := le_of_abs_le (M.cB.abs_apply_le (s₁, a))
    have h4 : M.Q v (s₁, a) = M.cB (s₁, a) + M.γ * ∫ s', v s' ∂M.P (s₁, a) := rfl
    rw [hZ.gradB_eq, ← hv, h4]
    linarith
  set E := exp (L₀ - K / (2 * M.τ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have key : ∀ a, M.dens Z (s₁, a) - 2 / K * |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)|
      - E * M.dens Z (s₁, a) ≤ |M.dens Z (s₁, a) - M.dens Z₀ (s₁, a)| := fun a ↦ by
    have hp := dens_pos (M := M) Z (s₁, a)
    rcases le_or_gt (K / (2 * M.τ)) (Z (s₁, a)) with h | h
    · have h1 : M.dens Z₀ (s₁, a) ≤ E * M.dens Z (s₁, a) := by
        rw [hZ₀.dens_eq, hZ.dens_eq, hE, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [(le_of_abs_le (Z₀.abs_apply_le (s₁, a))).trans hL₀])
      have h2 : 0 ≤ 2 / K * |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)| := by positivity
      linarith [le_abs_self (M.dens Z (s₁, a) - M.dens Z₀ (s₁, a))]
    · have h1 : M.τ * Z (s₁, a) < K / 2 := by
        rw [lt_div_iff₀ (by positivity)] at h; linarith
      have h2 : K / 2 ≤ -M.gradB Z (s₁, a) := by linarith [hg a]
      have h3 : M.dens Z (s₁, a) ≤ 2 / K * |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)| := by
        rw [abs_mul, abs_of_pos hp, abs_of_nonneg ((by positivity : 0 ≤ K / 2).trans h2)]
        calc M.dens Z (s₁, a) = 2 / K * (K / 2 * M.dens Z (s₁, a)) := by field_simp
          _ ≤ _ := by gcongr
      linarith [abs_nonneg (M.dens Z (s₁, a) - M.dens Z₀ (s₁, a)), mul_pos hE0 hp]
  have i1 := ((isBdd_dens (M := M) Z).section_right s₁).integrable M.μ
  have i0 := ((isBdd_dens (M := M) Z₀).section_right s₁).integrable M.μ
  have i2 := ((isL1_gradB (M := M) Z).1 s₁).abs
  have h1 := integral_mono ((i1.sub (i2.const_mul (2 / K))).sub (i1.const_mul E))
    (i1.sub i0).abs key
  simp only [Pi.sub_apply] at h1
  have e1 : ∫ a, (M.dens Z (s₁, a) - 2 / K * |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)|
      - E * M.dens Z (s₁, a)) ∂M.μ
      = 1 - 2 / K * ∫ a, |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)| ∂M.μ - E := by
    have i3 : Integrable (fun a ↦ M.dens Z (s₁, a)
        - 2 / K * |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)|) M.μ := i1.sub (i2.const_mul (2 / K))
    rw [integral_sub i3 (i1.const_mul E), integral_sub i1 (i2.const_mul (2 / K)),
      integral_const_mul, integral_const_mul, integral_dens, mul_one]
  rw [e1] at h1
  have h2 := (h1.trans (integral_abs_dens_sub_le Z Z₀ s₁)).trans hd
  have h3 : ∫ a, |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)| ∂M.μ ≤ C := by
    rw [frField_policyB] at hC
    exact (integral_abs_le_norm (isL1_gradB Z) s₁).trans hC
  have h4 : 2 / K * ∫ a, |-M.gradB Z (s₁, a) * M.dens Z (s₁, a)| ∂M.μ ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]; linarith
  have h5 : E ≤ 1 / 4 := by
    have h6 : L₀ + 2 ≤ K / (2 * M.τ) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h7 : (4 : ℝ) ≤ exp 2 := by
      have := Real.add_one_le_exp 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    calc E ≤ exp (-2) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 4 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h7
  linarith

section Flow

variable {κ κ' : ℝ → Kernel S A} [∀ t, IsMarkovKernel (κ t)] [∀ t, IsMarkovKernel (κ' t)] {T : ℝ}

omit [∀ t, IsMarkovKernel (κ' t)] in
lemma IsFRFlow.mono {I J : Set ℝ} (hκ : M.IsFRFlow I κ) (hJ : J ⊆ I) : M.IsFRFlow J κ :=
  ⟨fun t ht ↦ hκ.memPiMu t (hJ ht), fun t ht ↦ (hκ.hasDerivWithinAt t (hJ ht)).mono hJ,
    hκ.continuousOn.mono hJ⟩

omit [∀ t, IsMarkovKernel (κ' t)] in
/-- Along a solution on `[0, T]`, the value functions are bounded from above. -/
lemma IsFRFlow.exists_V_le (hκ : M.IsFRFlow (Icc 0 T) κ) :
    ∃ B, ∀ t ∈ Icc 0 T, ∀ s, M.V (κ t) s ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ.continuousOn
  have key : ∃ B, ∀ t ∈ Icc 0 T, t ∈ Icc 0 T → ∀ s, M.V (κ t) s ≤ B := by
    refine isCompact_Icc.induction_on
      (p := fun J ↦ ∃ B, ∀ t ∈ J, t ∈ Icc 0 T → ∀ s, M.V (κ t) s ≤ B)
      ⟨0, fun _ h ↦ h.elim⟩ (fun J J' hJ ⟨B, hB⟩ ↦ ⟨B, fun t ht ↦ hB t (hJ ht)⟩) ?_ ?_
    · rintro J J' ⟨B, hB⟩ ⟨B', hB'⟩
      refine ⟨max B B', fun t ht htT s ↦ ?_⟩
      rcases ht with ht | ht
      · exact (hB t ht htT s).trans (le_max_left _ _)
      · exact (hB' t ht htT s).trans (le_max_right _ _)
    · intro t₀ ht₀
      obtain ⟨Z₀, hZ₀, hN₀⟩ := (hκ.memPiMu t₀ ht₀).exists_normalised
      have hc := tendsto_iff_norm_sub_tendsto_zero.1
        (hκ.hasDerivWithinAt t₀ ht₀).continuousWithinAt
      refine ⟨_, hc.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        1 / (1 - M.γ) * (‖M.cB‖ + 1 + 8 * C + 2 * M.τ * (‖Z₀‖ + 2)), fun t ht htT s ↦ ?_⟩
      obtain ⟨Z, hZ, hN⟩ := (hκ.memPiMu t htT).exists_normalised
      have h1 := hC t htT
      have h2 : ‖M.kerDens (κ t) - M.kerDens (κ t₀)‖ ≤ 1 / 4 := ht
      rw [frField_congr hZ] at h1
      rw [hZ, hZ₀] at h2
      rw [V_congr hZ]
      exact V_le_of_close hN hN₀ h1 le_rfl h2 s
  exact key.imp fun B hB t ht ↦ hB t ht ht

/-! ### Boundedness of the log-densities -/

omit [∀ t, IsMarkovKernel (κ' t)] in
/-- The derivative of `t ↦ π_t(E | s)`. -/
lemma IsFRFlow.hasDerivWithinAt_setIntegral (hκ : M.IsFRFlow (Icc 0 T) κ) {ζ : ℝ → Bb (S × A)}
    (hζ : ∀ t ∈ Icc 0 T, κ t = M.policyB (ζ t)) (hN : ∀ t ∈ Icc 0 T, M.Normalised (ζ t)) (s : S)
    (E : Set A) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ a in E, exp (ζ t (s, a)) ∂M.μ)
      (∫ a in E, -M.gradB (ζ t) (s, a) * exp (ζ t (s, a)) ∂M.μ) (Icc 0 T) t := by
  have h1 : ∀ r ∈ Icc 0 T, ∫ a in E, exp (ζ r (s, a)) ∂M.μ
      = setIntegralCLM M.μ s E (M.kerDens (κ r)) := fun r hr ↦ by
    rw [hζ r hr, kerDens_policyB, setIntegralCLM_toKerL1 (isBdd_dens _).isL1]
    simp_rw [(hN r hr).dens_eq]
  have h2 : setIntegralCLM M.μ s E (M.frField (κ t))
      = ∫ a in E, -M.gradB (ζ t) (s, a) * exp (ζ t (s, a)) ∂M.μ := by
    rw [frField_congr (hζ t ht), frField_policyB, setIntegralCLM_toKerL1 (isL1_gradB _)]
    simp_rw [(hN t ht).dens_eq]
  rw [← h2]
  exact ((setIntegralCLM M.μ s E).hasFDerivAt.comp_hasDerivWithinAt t
    (hκ.hasDerivWithinAt t ht)).congr h1 (h1 t ht)

omit [∀ t, IsMarkovKernel (κ' t)] in
/-- Along a solution of the Fisher–Rao flow on `[0, T]`, the log-densities `ln (dπ_t/dμ)` are bounded
uniformly in `t`. -/
theorem IsFRFlow.exists_bound (hT : 0 ≤ T) (hκ : M.IsFRFlow (Icc 0 T) κ) :
    ∃ L, ∀ t ∈ Icc 0 T, ∃ Z, κ t = M.policyB Z ∧ M.Normalised Z ∧ ‖Z‖ ≤ L := by
  have hτ := M.τ_pos
  have hγ := M.γ_nonneg
  obtain ⟨B, hB⟩ := hκ.exists_V_le
  choose! ζ hζ hN using fun t ht ↦ (hκ.memPiMu t ht).exists_normalised
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  -- a bound for `Q - V`
  set R₀ := max |B| (1 / (1 - M.γ) * ‖M.cB‖)
  have hR0 : 0 ≤ R₀ := (abs_nonneg B).trans (le_max_left _ _)
  have hV : ∀ t ∈ Icc 0 T, ‖M.valueB (ζ t)‖ ≤ R₀ := fun t ht ↦
    Bb.norm_le hR0 fun s ↦ abs_le.2 ⟨(neg_le_neg (le_max_right _ _)).trans (le_V _ s), by
      have := hB t ht s
      rw [V_congr (hζ t ht)] at this
      exact this.trans ((le_abs_self B).trans (le_max_left _ _))⟩
  set M₀ := ‖M.cB‖ + M.γ * R₀ + R₀ with hM₀
  have hM0 : 0 ≤ M₀ := by positivity
  have hg : ∀ t ∈ Icc 0 T, ∀ x, |M.gradB (ζ t) x - M.τ * ζ t x| ≤ M₀ := fun t ht x ↦ by
    have h1 := abs_Q_le (M := M) (M.valueB (ζ t)) x
    have h2 := ((M.valueB (ζ t)).abs_apply_le x.1).trans (hV t ht)
    have h3 := mul_le_mul_of_nonneg_left (hV t ht) hγ
    have e : M.gradB (ζ t) x - M.τ * ζ t x = M.Q (M.valueB (ζ t)) x - M.valueB (ζ t) x.1 := by
      rw [(hN t ht).gradB_eq]; ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have ie : ∀ (t : ℝ) (s : S), Integrable (fun a ↦ exp (ζ t (s, a))) M.μ := fun t s ↦
    integrable_exp_of_bdd ((ζ t).isBdd.section_right s).1 fun a ↦ (ζ t).abs_apply_le _
  have ig : ∀ t ∈ Icc 0 T, ∀ s : S,
      Integrable (fun a ↦ -M.gradB (ζ t) (s, a) * exp (ζ t (s, a))) M.μ := fun t ht s ↦ by
    simpa only [(hN t ht).dens_eq] using (isL1_gradB (M := M) (ζ t)).1 s
  -- upper bound for the densities
  set k := max ‖ζ 0‖ (M₀ / M.τ + 1)
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (le_max_left _ _)
  have hk : M₀ - M.τ * k ≤ -M.τ := by
    have h1 : M₀ / M.τ + 1 ≤ k := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at h2
    linarith
  have hup : ∀ t ∈ Icc 0 T, ∀ s, ∀ᵐ a ∂M.μ, ζ t (s, a) ≤ k := fun t ht s ↦ by
    have h1 : (fun a ↦ exp (ζ t (s, a))) ≤ᵐ[M.μ] fun _ ↦ exp k := by
      refine ae_le_of_forall_setIntegral_le (ie t s) (integrable_const _) fun E hE _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul]
      rcases (measureReal_nonneg (μ := M.μ) (s := E)).eq_or_lt with hE0 | hE0
      · rw [← hE0, zero_mul, setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 hE0.symm)]
      have hd := fun r (hr : r ∈ Icc 0 T) ↦ hκ.hasDerivWithinAt_setIntegral hζ hN s E hr
      refine image_le_of_deriv_right_lt_deriv_boundary' (B := fun _ ↦ M.μ.real E * exp k)
        (B' := fun _ ↦ 0) (fun r hr ↦ (hd r hr).continuousWithinAt)
        (fun r hr ↦ hasDerivWithinAt_Ici_of_Icc (hd r (Ico_subset_Icc_self hr)) hr) ?_
        continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _) (fun r hr hrE ↦ ?_) ht
      · rw [← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono (ie 0 s).integrableOn (integrable_const _).integrableOn fun a ↦
          Real.exp_le_exp.2 ((le_of_abs_le ((ζ 0).abs_apply_le _)).trans (le_max_left _ _))
      · have hr' := Ico_subset_Icc_self hr
        have h2 : ∀ a, -M.gradB (ζ r) (s, a) * exp (ζ r (s, a))
            ≤ (M₀ - M.τ * k - M.τ) * exp (ζ r (s, a)) + M.τ * exp k := fun a ↦ by
          have h3 := (abs_le.1 (hg r hr' (s, a))).1
          have h4 : (k - ζ r (s, a) + 1) * exp (ζ r (s, a)) ≤ exp k := by
            have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k - ζ r (s, a)))
              (Real.exp_pos (ζ r (s, a))).le
            rwa [← Real.exp_add, sub_add_cancel] at this
          have h5 := mul_le_mul_of_nonneg_right (by linarith :
            -M.gradB (ζ r) (s, a) ≤ M₀ - M.τ * ζ r (s, a)) (Real.exp_pos (ζ r (s, a))).le
          have h6 := mul_le_mul_of_nonneg_left h4 hτ.le
          linarith
        have h3 := setIntegral_mono (s := E) (ig r hr' s).integrableOn
          (((ie r s).const_mul _).add (integrable_const _)).integrableOn h2
        simp only [Pi.add_apply] at h3
        rw [integral_add ((ie r s).const_mul _).integrableOn (integrable_const _).integrableOn,
          integral_const_mul, setIntegral_const, smul_eq_mul, hrE] at h3
        have h4 : 0 < M.μ.real E * exp k := by positivity
        have h5 := mul_le_mul_of_nonneg_right hk h4.le
        have h6 := mul_pos hτ h4
        linarith
    filter_upwards [h1] with a ha using Real.exp_le_exp.1 ha
  -- lower bound for the densities
  set R := M₀ + M.τ * k with hR
  have hR0' : 0 ≤ R := by positivity
  have hlow : ∀ t ∈ Icc 0 T, ∀ s, ∀ᵐ a ∂M.μ, -(R * T + ‖ζ 0‖) ≤ ζ t (s, a) := fun t ht s ↦ by
    have h1 : (fun _ ↦ exp (-(R * T + ‖ζ 0‖))) ≤ᵐ[M.μ] fun a ↦ exp (ζ t (s, a)) := by
      refine ae_le_of_forall_setIntegral_le (integrable_const _) (ie t s) fun E hE _ ↦ ?_
      have he : ∀ r, HasDerivAt (fun r ↦ exp (R * r)) (exp (R * r) * R) r := fun r ↦ by
        simpa using ((hasDerivAt_id r).const_mul R).exp
      have hd := fun r (hr : r ∈ Icc 0 T) ↦ (he r).hasDerivWithinAt.mul
        (hκ.hasDerivWithinAt_setIntegral hζ hN s E hr)
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun r hr ↦ (hd r hr).continuousWithinAt)
        (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset) fun r hr ↦ by
          have hr := interior_subset hr
          rw [mul_assoc, ← mul_add]
          refine mul_nonneg (Real.exp_pos _).le ?_
          rw [← integral_const_mul, ← integral_add ((ie r s).const_mul _).integrableOn
            (ig r hr s).integrableOn]
          refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
          filter_upwards [hup r hr s] with a ha
          have h3 := (abs_le.1 (hg r hr (s, a))).2
          have h4 := mul_le_mul_of_nonneg_left ha hτ.le
          rw [Pi.zero_apply, ← add_mul]
          exact mul_nonneg (by linarith) (Real.exp_pos _).le
      have h2 := hmono h0 ht ht.1
      simp only [Pi.mul_apply, mul_zero, Real.exp_zero, one_mul] at h2
      have h3 : M.μ.real E * exp (-‖ζ 0‖) ≤ ∫ a in E, exp (ζ 0 (s, a)) ∂M.μ := by
        rw [← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono (integrable_const _).integrableOn (ie 0 s).integrableOn fun a ↦
          Real.exp_le_exp.2 (neg_le_of_abs_le ((ζ 0).abs_apply_le _))
      have h4 : exp (R * t) ≤ exp (R * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hR0')
      have h5 : 0 ≤ ∫ a in E, exp (ζ t (s, a)) ∂M.μ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      rw [setIntegral_const, smul_eq_mul, neg_add, Real.exp_add, Real.exp_neg (R * T),
        mul_left_comm, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
      linarith [mul_le_mul_of_nonneg_right h4 h5]
    filter_upwards [h1] with a ha using Real.exp_le_exp.1 ha
  -- choose a bounded version of the log-density
  refine ⟨max k (R * T + ‖ζ 0‖), fun t ht ↦ ?_⟩
  set L := max k (R * T + ‖ζ 0‖)
  have hc : ∀ s, (fun a ↦ (ζ t).clamp L (s, a)) =ᵐ[M.μ] fun a ↦ ζ t (s, a) := fun s ↦ by
    filter_upwards [hup t ht s, hlow t ht s] with a h1 h2
    rw [Bb.clamp_apply, min_eq_left (h1.trans (le_max_left _ _)),
      max_eq_right ((neg_le_neg (le_max_right _ _)).trans h2)]
  have hcN : M.Normalised ((ζ t).clamp L) := fun s ↦ by
    rw [← hN t ht s]
    refine integral_congr_ae ?_
    filter_upwards [hc s] with a ha
    rw [ha]
  refine ⟨_, (hζ t ht).trans (policyB_eq_of_ae fun s ↦ ?_), hcN,
    Bb.norm_clamp_le (hk0.trans (le_max_left _ _)) _⟩
  filter_upwards [hc s] with a ha
  rw [(hN t ht).dens_eq, hcN.dens_eq, ha]

/-! ### Uniqueness -/

/-- Two solutions of the Fisher–Rao flow on `[0, T]` with the same initial value agree. -/
theorem IsFRFlow.eqOn_Icc (hκ : M.IsFRFlow (Icc 0 T) κ) (hκ' : M.IsFRFlow (Icc 0 T) κ')
    (h0 : κ 0 = κ' 0) : EqOn κ κ' (Icc 0 T) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨L, hL⟩ := hκ.exists_bound hT
  obtain ⟨L', hL'⟩ := hκ'.exists_bound hT
  obtain ⟨K, -, hK⟩ := exists_lipschitz_frField M (max L L')
  have hd := fun r (hr : r ∈ Icc 0 T) ↦
    (hκ.hasDerivWithinAt r hr).sub (hκ'.hasDerivWithinAt r hr)
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := 0)
    (fun r hr ↦ (hd r hr).continuousWithinAt)
    (fun r hr ↦ hasDerivWithinAt_Ici_of_Icc (hd r (Ico_subset_Icc_self hr)) hr)
    (by simp [h0]) (fun r hr ↦ by
      have hr := Ico_subset_Icc_self hr
      obtain ⟨Z, hZ, hN, hZL⟩ := hL r hr
      obtain ⟨Z', hZ', hN', hZL'⟩ := hL' r hr
      have := hK Z Z' hN hN' (hZL.trans (le_max_left _ _)) (hZL'.trans (le_max_right _ _))
      rw [← frField_congr hZ, ← frField_congr hZ', ← hZ, ← hZ'] at this
      simpa using this) t ht
  rw [gronwallBound_ε0_δ0] at key
  exact eq_of_kerDens_eq (hκ.memPiMu t ht) (hκ'.memPiMu t ht)
    (sub_eq_zero.1 (norm_le_zero_iff.1 key))

/-- **Theorem 2.7**, second part. For every `π₀ ∈ Π_μ`, the Fisher–Rao flow (2.9) has exactly one
solution `π ∈ C¹([0, ∞); Π_μ)` with initial value `π₀`. -/
theorem exists_unique_frFlow {κ₀ : Kernel S A} (h₀ : M.MemPiMu κ₀) :
    ∃ (κ : ℝ → Kernel S A) (_ : ∀ t, IsMarkovKernel (κ t)),
      (κ 0 = κ₀ ∧ M.IsFRFlow (Ici 0) κ) ∧
      ∀ (κ' : ℝ → Kernel S A) [∀ t, IsMarkovKernel (κ' t)],
        κ' 0 = κ₀ → M.IsFRFlow (Ici 0) κ' → EqOn κ' κ (Ici 0) := by
  obtain ⟨Z₀, rfl⟩ := M.memPiMu_iff_exists_policyB.1 h₀
  obtain ⟨Z, ⟨hZ0, hZ⟩, -⟩ := exists_unique_mdFlow (M := M) Z₀
  refine ⟨fun t ↦ M.policyB (Z t), fun t ↦ inferInstance, ⟨by simp only [hZ0], hZ.isFRFlow⟩,
    fun κ' _ h0 hκ' t ht ↦ ?_⟩
  exact (hκ'.mono (Icc_subset_Ici_self)).eqOn_Icc (hZ.isFRFlow.mono Icc_subset_Ici_self)
    (by simp only [h0, hZ0]) (right_mem_Icc.2 ht)

/-! ### From the Fisher–Rao flow to the mirror descent flow -/

/-- `h ↦ ∫ h(s, a) m(da)` as a continuous linear functional on `B_b(S × A)`. -/
def meanCLM (m : Measure A) [IsProbabilityMeasure m] (s : S) : Bb (S × A) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun h := ∫ a, h (s, a) ∂m
      map_add' h k := integral_add ((h.isBdd.section_right s).integrable m)
        ((k.isBdd.section_right s).integrable m)
      map_smul' r h := integral_const_mul r _ }
    1 fun h ↦ by rw [one_mul]; exact abs_integral_le_of_bdd fun a ↦ h.abs_apply_le _

/-- `Z ↦ ln ∫ exp (Z(s, a)) μ(da)` has the derivative `h ↦ ∫ h(s, a) 𝛑(Z)(da | s)`. -/
lemma hasFDerivAt_log_integral_exp (Z : Bb (S × A)) (s : S) :
    HasFDerivAt (fun Z : Bb (S × A) ↦ log (∫ a, exp (Z (s, a)) ∂M.μ))
      (meanCLM (M.policyB Z s) s) Z := by
  refine hasFDerivAt_of_sq (C := 20) fun h hh ↦ ?_
  have hm := (h.isBdd.section_right s).1
  have hδ : ∀ a, |h (s, a)| ≤ ‖h‖ := fun a ↦ h.abs_apply_le _
  have h1 := integral_le_log_integral_exp (ν := M.policyB Z s) hm hδ
  have h2 := log_integral_exp_sub_le_sq (ν := M.policyB Z s) hm hδ hh
  have h3 : meanCLM (M.policyB Z s) s h = ∫ a, h (s, a) ∂M.policyB Z s := rfl
  rw [integral_exp_policyB, Real.log_div (integral_exp_pos' _ s).ne' (integral_exp_pos' _ s).ne']
    at h1 h2
  rw [h3, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (sq_nonneg ‖h‖)]

/-- The normalisation `∫ exp Z_t dμ = 1` is preserved by the mirror descent flow. -/
lemma IsMDFlow.normalised {Z : ℝ → Bb (S × A)} (hZ : M.IsMDFlow (Ici 0) Z)
    (h0 : M.Normalised (Z 0)) {t : ℝ} (ht : 0 ≤ t) : M.Normalised (Z t) := fun s ↦ by
  have he : ∀ r, HasDerivAt (fun r ↦ exp (M.τ * r)) (exp (M.τ * r) * M.τ) r := fun r ↦ by
    simpa using ((hasDerivAt_id r).const_mul M.τ).exp
  have hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt
      (fun r ↦ exp (M.τ * r) * log (∫ a, exp (Z r (s, a)) ∂M.μ)) 0 (Icc 0 t) r := fun r hr ↦ by
    refine ((he r).hasDerivWithinAt.mul ((hasFDerivAt_log_integral_exp (Z r)
      s).comp_hasDerivWithinAt r ((hZ r hr.1).mono Icc_subset_Ici_self))).congr_deriv ?_
    have ig : Integrable (fun a ↦ -M.gradB (Z r) (s, a)) (M.policyB (Z r) s) :=
      (((M.gradB (Z r)).isBdd.section_right s).integrable _).neg
    have h1 : meanCLM (M.policyB (Z r) s) s (M.mdField (Z r))
        = -(M.τ * log (∫ a, exp (Z r (s, a)) ∂M.μ)) := by
      change ∫ a, M.mdField (Z r) (s, a) ∂M.policyB (Z r) s = _
      simp only [mdField_eq]
      rw [integral_sub ig (integrable_const _), integral_neg, M.integral_gradB_self]
      simp
    rw [h1, Function.comp_apply]
    ring
  have h1 := constant_of_has_deriv_right_zero (fun r hr ↦ (hd r hr).continuousWithinAt)
    (fun r hr ↦ hasDerivWithinAt_Ici_of_Icc (hd r (Ico_subset_Icc_self hr)) hr) t
    (right_mem_Icc.2 ht)
  rw [h0 s, Real.log_one, mul_zero] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  rw [← Real.exp_log (integral_exp_pos' (M := M) (Z t) s), h2, Real.exp_zero]

omit [∀ t, IsMarkovKernel (κ' t)] in
/-- **Lemma 2.4 (2).** Let `π = κ` solve the Fisher–Rao flow (2.9) on `[0, T)`. Then there is a
solution `Z` of the mirror descent flow (2.10) with `π_t = 𝛑(Z_t)` and `Z_t = ln (dπ_t/dμ)`, up to
`μ`-null sets, for all `t ∈ [0, T)`. -/
theorem IsFRFlow.exists_mdFlow (hT : 0 < T) (hκ : M.IsFRFlow (Ico 0 T) κ) :
    ∃ Z, M.IsMDFlow (Ici 0) Z ∧ ∀ t ∈ Ico 0 T, κ t = M.policyB (Z t) ∧
      ∀ s, (fun a ↦ Z t (s, a)) =ᵐ[M.μ] llr (κ t s) M.μ := by
  obtain ⟨Z₀, h0, hN⟩ := (hκ.memPiMu 0 (left_mem_Ico.2 hT)).exists_normalised
  obtain ⟨Z, ⟨hZ0, hZ⟩, -⟩ := exists_unique_mdFlow (M := M) Z₀
  refine ⟨Z, hZ, fun t ht ↦ ?_⟩
  have h1 : κ t = M.policyB (Z t) :=
    (hκ.mono (Icc_subset_Ico_right ht.2)).eqOn_Icc (hZ.isFRFlow.mono Icc_subset_Ici_self)
      (by simp only [h0, hZ0]) (right_mem_Icc.2 ht.1)
  refine ⟨h1, fun s ↦ ?_⟩
  have hNt := hZ.normalised (hZ0 ▸ hN) ht.1 s
  have h2 := log_rnDeriv_tilted_left_self (μ := M.μ) (integrable_exp_of_bdd
    ((Z t).isBdd.section_right s).1 fun a ↦ (Z t).abs_apply_le _)
  rw [h1, (M.isGibbs_policyB (Z t)).2 s]
  filter_upwards [h2] with a ha
  rw [llr, ha, hNt, Real.log_one, sub_zero]

/-! ### Convergence -/

omit [∀ t, IsMarkovKernel (κ' t)] in
/-- **Theorem 2.8**, for the Fisher–Rao flow. Let `π = κ` solve (2.9) on `[0, ∞)` and let
`π^*_τ(da | s) = exp (-(Q^*_τ(s, a) - V^*_τ(s)) / τ) μ(da)`. Then for all `ρ ∈ 𝒫(S)` and `t > 0`,
* `V^{π_t}_τ(ρ) - V^*_τ(ρ) ≤ τ / ((1 - γ) (e^{τt} - 1)) ∫ KL(π^*_τ | π_0) dd^{π^*_τ}_ρ`;
* `∫ ‖π_t - π^*_τ‖² dd^{π^*_τ}_ρ ≤ 2 e^{-τt} ∫ KL(π^*_τ | π_0) dd^{π^*_τ}_ρ`, with the total variation
  norm. -/
theorem linear_convergence_frFlow [MeasurableSpace.CountablyGenerated A]
    (hκ : M.IsFRFlow (Ici 0) κ) {κs : Kernel S A} [IsMarkovKernel κs]
    (hs : ∀ s, κs s = M.μ.withDensity fun a ↦
      ENNReal.ofReal (exp (-(M.Q M.optV (s, a) - M.optV s) / M.τ)))
    (ρ : Measure S) [IsProbabilityMeasure ρ] {t : ℝ} (ht : 0 < t) :
    ∫ s, M.V (κ t) s ∂ρ - ∫ s, M.optV s ∂ρ
        ≤ M.τ / ((1 - M.γ) * (exp (M.τ * t) - 1))
          * ∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂M.occ κs ρ ∧
      ∫ s, tvDist (κ t s) (κs s) ^ 2 ∂M.occ κs ρ
        ≤ 2 * exp (-M.τ * t) * ∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂M.occ κs ρ := by
  obtain ⟨Z, hZ, h⟩ := (hκ.mono Ico_subset_Ici_self).exists_mdFlow (by linarith : 0 < t + 1)
  have h0 := (h 0 ⟨le_rfl, by linarith⟩).1
  have h1 := (h t ⟨ht.le, by linarith⟩).1
  rw [V_congr h1, h0, h1]
  exact linear_convergence hZ hs ρ ht

end Flow

/-- The setting of the paper, Polish state and action spaces. The hypotheses of
`linear_convergence_frFlow` can be met for every initial policy `π₀ ∈ Π_μ`: the Fisher–Rao flow has a
solution, and the optimal policy `π^*_τ` exists. -/
example [TopologicalSpace S] [PolishSpace S] [BorelSpace S] [TopologicalSpace A] [PolishSpace A]
    [BorelSpace A] (M : RegMDP S A) {κ₀ : Kernel S A} (h₀ : M.MemPiMu κ₀) (ρ : Measure S)
    [IsProbabilityMeasure ρ] :
    ∃ (κs : Kernel S A) (_ : IsMarkovKernel κs) (κ : ℝ → Kernel S A)
      (_ : ∀ t, IsMarkovKernel (κ t)), (∀ s, M.value (.stationary κs) s = M.optValue s) ∧
      κ 0 = κ₀ ∧ M.IsFRFlow (Ici 0) κ ∧ ∀ t > 0, ∫ s, M.V (κ t) s ∂ρ - ∫ s, M.optV s ∂ρ
        ≤ M.τ / ((1 - M.γ) * (exp (M.τ * t) - 1))
          * ∫ s, (klDiv (κs s) (κ₀ s)).toReal ∂M.occ κs ρ := by
  obtain ⟨v, -, hopt, -, -, -, κs, hκs, hs, hval⟩ := M.dpp
  have hv : M.optV = v := funext fun s ↦ by rw [optV, hopt, EReal.toReal_coe]
  obtain ⟨κ, hκ, ⟨h0, hflow⟩, -⟩ := exists_unique_frFlow h₀
  exact ⟨κs, hκs, κ, hκ, hval, h0, hflow, fun t ht ↦
    h0 ▸ (linear_convergence_frFlow hflow (hv ▸ hs) ρ ht).1⟩

end RegMDP

end FisherRaoMDP
