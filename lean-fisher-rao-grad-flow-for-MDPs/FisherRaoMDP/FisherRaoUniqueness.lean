module

public import FisherRaoMDP.LogDensityBound

/-!
# The Fisher–Rao flow: uniqueness and convergence

* `RegMDP.IsFRFlow.exists_bound`: along a solution of the Fisher–Rao flow (2.9) on `[0, T]`, the
  log-densities `ln (dπ_t/dμ)` are bounded uniformly in `t`.
* `RegMDP.IsFRFlow.exists_mdFlow`: Lemma 2.4 (2) of the paper. A solution of the Fisher–Rao flow is
  given by a solution `Z` of the mirror descent flow, and `Z_t = ln (dπ_t/dμ)` almost everywhere.
* `RegMDP.exists_unique_frFlow`: the second part of Theorem 2.7 of the paper.
* `RegMDP.linear_convergence_frFlow`: Theorem 2.8 of the paper for the Fisher–Rao flow.
* `RegMDP.tendsto_V_frFlow`: Remark 2.9 of the paper (pointwise convergence) for the same flow.

Since a solution `t ↦ π_t` is only assumed to be `C¹` in the norm `sup_s ‖·‖`, neither
`V^{π_t}_τ` nor `ln (dπ_t/dμ)` is known in advance to be locally bounded in `t`. First,
`V^{π_t}_τ` is locally bounded, because a large value of `V^{π_t}_τ` would force a large velocity
(`V_le_of_close`). The flow is then an approximate flow with the bounded functions
`Q_t = Q^{π_t}_τ`, so `ln (dπ_t/dμ)` is bounded by `IsApproxFRFlow.exists_bound`. On policies with
bounded log-densities the field is Lipschitz, and uniqueness follows from Grönwall's inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable {M : RegMDP S A}

/-! ### Boundedness of the value function -/

lemma V_eq_integral {Z : Bb (S × A)} (hZ : M.Normalised Z) (s : S) : M.valueB Z s
    = ∫ a, (M.QB (M.valueB Z) (s, a) + M.τ * Z (s, a)) ∂M.policyB Z s := by
  have h := M.integral_gradB_self Z s
  simp only [hZ.gradB_eq] at h
  have i1 : Integrable (fun a ↦ M.Q (M.valueB Z) (s, a) + M.τ * Z (s, a)) (M.policyB Z s) :=
    (((M.QB (M.valueB Z)).isBdd.section_right s).add
      ((Z.isBdd.section_right s).const_mul _)).integrable _
  rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact (sub_eq_zero.1 h).symm

lemma centred_QB {Z : Bb (S × A)} (hZ : M.Normalised Z) (x : S × A) :
    M.centred (M.QB (M.valueB Z)) Z x = M.gradB Z x := by
  rw [centred, ← V_eq_integral hZ, hZ.gradB_eq]; rfl

/-- If `𝛑(Z)` is close to `𝛑(Z₀)` and the Fisher–Rao field at `𝛑(Z)` has norm at most `C`, then
`V^{𝛑(Z)}_τ` is bounded from above in terms of `C` and `‖Z₀‖`. -/
lemma V_le_of_close {Z Z₀ : Bb (S × A)} (hZ : M.Normalised Z) (hZ₀ : M.Normalised Z₀) {C L₀ : ℝ}
    (hC : ‖M.frField (M.policyB Z)‖ ≤ C) (hL₀ : ‖Z₀‖ ≤ L₀)
    (hd : ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z₀)‖ ≤ 1 / 4) (s : S) :
    M.V (M.policyB Z) s ≤ 1 / (1 - M.γ) * (‖M.cB‖ + M.τ * (L₀ + 1) + 2 * C) := by
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have : Nonempty S := ⟨s⟩
  set v := M.valueB Z with hv
  set m := ⨆ s, v s
  have hm : ∀ s, v s ≤ m := le_ciSup
    ⟨‖v‖, by rintro _ ⟨s, rfl⟩; exact le_of_abs_le (v.abs_apply_le s)⟩
  have key : ∀ s, v s ≤ ‖M.cB‖ + M.γ * m + M.τ * (L₀ + 1) + 2 * C := fun s ↦ by
    by_contra! hs
    set K := v s - ‖M.cB‖ - M.γ * m - M.τ * (L₀ + 1) with hK
    have hK0 : 2 * C < K := by linarith
    -- where `Z ≤ L₀ + 1`, the field is at least `K`; elsewhere the density has at least doubled
    have h1 : ∀ a, K * M.dens Z (s, a) ≤ |-M.gradB Z (s, a) * M.dens Z (s, a)|
        + 2 * K * |M.dens Z (s, a) - M.dens Z₀ (s, a)| := fun a ↦ by
      have hp := dens_pos (M := M) Z (s, a)
      rcases le_or_gt (Z (s, a)) (L₀ + 1) with h | h
      · have h2 : ∫ s', v s' ∂M.P (s, a) ≤ m := by
          simpa using integral_mono (v.isBdd.integrable (M.P (s, a))) (integrable_const m) hm
        have h3 : K ≤ -M.gradB Z (s, a) := by
          have h4 : M.Q v (s, a) = M.cB (s, a) + M.γ * ∫ s', v s' ∂M.P (s, a) := rfl
          rw [hZ.gradB_eq, ← hv, h4]
          linarith [mul_le_mul_of_nonneg_left h2 M.γ_nonneg, mul_le_mul_of_nonneg_left h hτ.le,
            le_of_abs_le (M.cB.abs_apply_le (s, a))]
        have h4 := (mul_le_mul_of_nonneg_right h3 hp.le).trans (le_abs_self _)
        have : 0 ≤ 2 * K * |M.dens Z (s, a) - M.dens Z₀ (s, a)| := by
          have : 0 ≤ K := by linarith
          positivity
        linarith
      · have h2 : 2 * M.dens Z₀ (s, a) ≤ M.dens Z (s, a) := by
          rw [hZ₀.dens_eq, hZ.dens_eq]
          calc 2 * exp (Z₀ (s, a)) ≤ exp 1 * exp L₀ := by
                gcongr
                · linarith [Real.add_one_le_exp 1]
                · exact (le_of_abs_le (Z₀.abs_apply_le _)).trans hL₀
            _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have h3 : M.dens Z (s, a) ≤ 2 * |M.dens Z (s, a) - M.dens Z₀ (s, a)| := by
          linarith [le_abs_self (M.dens Z (s, a) - M.dens Z₀ (s, a))]
        have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ K)
        linarith [abs_nonneg (-M.gradB Z (s, a) * M.dens Z (s, a))]
    have i1 := ((isBdd_dens (M := M) Z).section_right s).integrable M.μ
    have i0 := ((isBdd_dens (M := M) Z₀).section_right s).integrable M.μ
    have i2 : Integrable (fun a ↦ |-M.gradB Z (s, a) * M.dens Z (s, a)|) M.μ :=
      ((isL1_gradB (M := M) Z).1 s).abs
    have i3 : Integrable (fun a ↦ 2 * K * |M.dens Z (s, a) - M.dens Z₀ (s, a)|) M.μ :=
      (i1.sub i0).abs.const_mul _
    have h2 := integral_mono (i1.const_mul K) (i2.add i3) h1
    simp only [Pi.add_apply] at h2
    rw [integral_const_mul, integral_dens, integral_add i2 i3, integral_const_mul] at h2
    have h3 : ∫ a, |-M.gradB Z (s, a) * M.dens Z (s, a)| ∂M.μ ≤ C := by
      rw [frField_policyB] at hC
      exact (integral_abs_le_norm (isL1_gradB Z) s).trans hC
    have h4 := mul_le_mul_of_nonneg_left ((integral_abs_dens_sub_le Z Z₀ s).trans hd)
      (by linarith : 0 ≤ 2 * K)
    linarith
  have h1 : m ≤ ‖M.cB‖ + M.γ * m + M.τ * (L₀ + 1) + 2 * C := ciSup_le key
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hγ]
  have h2 := mul_le_mul_of_nonneg_right (hm s) hγ.le
  rw [hv, valueB_apply] at h2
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
        1 / (1 - M.γ) * (‖M.cB‖ + M.τ * (‖Z₀‖ + 1) + 2 * C), fun t ht htT s ↦ ?_⟩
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
/-- A solution of the Fisher–Rao flow (2.9) solves the approximate flow (2.11) with
`Q_t = Q^{π_t}_τ`. -/
lemma IsFRFlow.isApproxFRFlow {I : Set ℝ} (hκ : M.IsFRFlow I κ) {Q : ℝ → Bb (S × A)}
    (hQ : ∀ t ∈ I, ∀ x, Q t x = M.Q (M.V (κ t)) x) : M.IsApproxFRFlow I Q κ := by
  refine ⟨hκ.memPiMu, fun t ht ↦ (hκ.hasDerivWithinAt t ht).continuousWithinAt, fun t ht _ ↦
    (hκ.hasDerivWithinAt t ht).congr_deriv ?_⟩
  obtain ⟨Z, hZ, hN⟩ := (hκ.memPiMu t ht).exists_normalised
  have h1 : Q t = M.QB (M.valueB Z) := Bb.ext fun x ↦ by rw [hQ t ht, V_congr hZ]; rfl
  rw [frField_congr hZ, frField_policyB, hZ, approxField_policyB hN, h1]
  simp_rw [centred_QB hN]

omit [∀ t, IsMarkovKernel (κ' t)] in
/-- Along a solution of the Fisher–Rao flow on `[0, T]`, the log-densities `ln (dπ_t/dμ)` are
bounded uniformly in `t`. -/
theorem IsFRFlow.exists_bound (hκ : M.IsFRFlow (Icc 0 T) κ) :
    ∃ L, ∀ t ∈ Icc 0 T, ∃ Z, κ t = M.policyB Z ∧ M.Normalised Z ∧ ‖Z‖ ≤ L := by
  have hγ := M.γ_nonneg
  obtain ⟨B, hB⟩ := hκ.exists_V_le
  choose! ζ hζ hN using fun t ht ↦ (hκ.memPiMu t ht).exists_normalised
  set R := max |B| (1 / (1 - M.γ) * ‖M.cB‖)
  have hR : 0 ≤ R := (abs_nonneg B).trans (le_max_left _ _)
  have hV : ∀ t ∈ Icc 0 T, ‖M.valueB (ζ t)‖ ≤ R := fun t ht ↦
    Bb.norm_le hR fun s ↦ abs_le.2 ⟨(neg_le_neg (le_max_right _ _)).trans (le_V _ s), by
      have := hB t ht s
      rw [V_congr (hζ t ht)] at this
      exact this.trans ((le_abs_self B).trans (le_max_left _ _))⟩
  refine (hκ.isApproxFRFlow (Q := fun t ↦ M.QB (M.valueB (ζ t))) fun t ht x ↦ by
    rw [V_congr (hζ t ht)]; rfl).exists_bound (B := ‖M.cB‖ + M.γ * R) fun t ht ↦ ?_
  exact Bb.norm_le (by positivity) fun x ↦ (abs_Q_le (M := M) (M.valueB (ζ t)) x).trans
    (by gcongr; exact hV t ht)

/-! ### Uniqueness -/

/-- Two solutions of the Fisher–Rao flow on `[0, T]` with the same initial value agree. -/
theorem IsFRFlow.eqOn_Icc (hκ : M.IsFRFlow (Icc 0 T) κ) (hκ' : M.IsFRFlow (Icc 0 T) κ')
    (h0 : κ 0 = κ' 0) : EqOn κ κ' (Icc 0 T) := by
  intro t ht
  obtain ⟨L, hL⟩ := hκ.exists_bound
  obtain ⟨L', hL'⟩ := hκ'.exists_bound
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

/-- First order expansion of `Z ↦ ln ∫ exp (Z(s, a)) μ(da)`, uniform in `s`. -/
lemma abs_log_integral_exp_add_sub_le (Z h : Bb (S × A)) (hh : ‖h‖ ≤ 1) (s : S) :
    |log (∫ a, exp ((Z + h) (s, a)) ∂M.μ) - log (∫ a, exp (Z (s, a)) ∂M.μ)
      - ∫ a, h (s, a) ∂M.policyB Z s| ≤ 20 * ‖h‖ ^ 2 := by
  have hm := (h.isBdd.section_right s).1
  have hδ : ∀ a, |h (s, a)| ≤ ‖h‖ := fun a ↦ h.abs_apply_le _
  have h1 := integral_le_log_integral_exp (ν := M.policyB Z s) hm hδ
  have h2 := log_integral_exp_sub_le_sq (ν := M.policyB Z s) hm hδ hh
  rw [integral_exp_policyB, Real.log_div (integral_exp_pos' _ s).ne' (integral_exp_pos' _ s).ne']
    at h1 h2
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (sq_nonneg ‖h‖)]

/-- `Z ↦ ln ∫ exp (Z(s, a)) μ(da)` has the derivative `h ↦ ∫ h(s, a) 𝛑(Z)(da | s)`. -/
lemma hasFDerivAt_log_integral_exp (Z : Bb (S × A)) (s : S) :
    HasFDerivAt (fun Z : Bb (S × A) ↦ log (∫ a, exp (Z (s, a)) ∂M.μ))
      (meanCLM (M.policyB Z s) s) Z :=
  hasFDerivAt_of_sq fun h hh ↦ abs_log_integral_exp_add_sub_le Z h hh s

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
  rw [h1]
  exact (llr_policyB_ae (hZ.normalised (hZ0 ▸ hN) ht.1) s).symm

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

omit [∀ t, IsMarkovKernel (κ' t)] in
/-- **Remark 2.9**, for the Fisher–Rao flow: `V^{π_t}_τ(s) → V^*_τ(s)` as `t → ∞`, for every
`s ∈ S`. -/
theorem tendsto_V_frFlow [MeasurableSpace.CountablyGenerated A] (hκ : M.IsFRFlow (Ici 0) κ)
    (s : S) : Filter.Tendsto (fun t ↦ M.V (κ t) s) Filter.atTop (𝓝 (M.optV s)) := by
  obtain ⟨Z₀, h0, -⟩ := (hκ.memPiMu 0 (mem_Ici.2 le_rfl)).exists_normalised
  obtain ⟨Z, ⟨hZ0, hZ⟩, -⟩ := exists_unique_mdFlow (M := M) Z₀
  refine (tendsto_V hZ s).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with t ht
  rw [V_congr ((hκ.mono Icc_subset_Ici_self).eqOn_Icc (hZ.isFRFlow.mono Icc_subset_Ici_self)
    (by simp only [h0, hZ0]) (right_mem_Icc.2 ht))]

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
