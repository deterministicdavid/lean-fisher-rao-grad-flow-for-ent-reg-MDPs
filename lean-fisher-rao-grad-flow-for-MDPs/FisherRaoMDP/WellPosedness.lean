module

public import FisherRaoMDP.GlobalODE
public import FisherRaoMDP.MirrorFlow
public import FisherRaoMDP.Convergence

/-!
# Well-posedness of the mirror descent flow

* `RegMDP.norm_valueB_sub_le`, `RegMDP.norm_QB_sub_le`: Lemma 4.1 of the paper (local Lipschitz
  continuity of `Z ↦ V^{𝛑(Z)}_τ` and `Z ↦ Q^{𝛑(Z)}_τ`).
* `RegMDP.apriori_bound`: Proposition 4.2 of the paper.
* `RegMDP.exists_unique_mdFlow`: the first part of Theorem 2.7 of the paper. The mirror descent flow
  (2.10) has exactly one solution on `[0, ∞)` for every `Z₀ ∈ B_b(S × A)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal NNReal Topology

noncomputable section

namespace FisherRaoMDP

/-! ### Pointwise truncation -/

namespace Bb

variable {X : Type*} [MeasurableSpace X]

/-- The pointwise truncation of `Z` to `[-L, L]`. -/
def clamp (L : ℝ) (Z : Bb X) : Bb X :=
  .mk (fun x ↦ max (-L) (min (Z x) L)) ⟨by have := Z.isBdd.1; fun_prop, |L| + ‖Z‖, fun x ↦ by
    have h := abs_le.1 (Z.abs_apply_le x)
    have h1 := neg_abs_le L
    have h2 := le_abs_self L
    refine abs_le.2 ⟨?_, max_le (by linarith [norm_nonneg Z])
      ((min_le_right _ _).trans (by linarith [norm_nonneg Z]))⟩
    exact (by linarith [norm_nonneg Z] : -(|L| + ‖Z‖) ≤ -L).trans (le_max_left _ _)⟩

lemma clamp_apply (L : ℝ) (Z : Bb X) (x : X) : clamp L Z x = max (-L) (min (Z x) L) := rfl

lemma norm_clamp_le {L : ℝ} (hL : 0 ≤ L) (Z : Bb X) : ‖clamp L Z‖ ≤ L :=
  norm_le hL fun _ ↦ abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clamp_eq_self {L : ℝ} {Z : Bb X} (h : ‖Z‖ ≤ L) : clamp L Z = Z := by
  ext x
  have := abs_le.1 ((Z.abs_apply_le x).trans h)
  rw [clamp_apply, min_eq_left this.2, max_eq_right this.1]

lemma norm_clamp_sub_le (L : ℝ) (Z Z' : Bb X) : ‖clamp L Z - clamp L Z'‖ ≤ ‖Z - Z'‖ :=
  norm_le (norm_nonneg _) fun x ↦ by
    refine le_trans ?_ ((Z - Z').abs_apply_le x)
    simp only [sub_apply, clamp_apply]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    simp

end Bb

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable (M : RegMDP S A)

/-! ### Bounds for the value function -/

/-- The cost function as an element of `B_b(S × A)`. -/
def cB : Bb (S × A) := .mk M.c M.c_bdd

/-- `Q_v` as an element of `B_b(S × A)`, for `v ∈ B_b(S)`. -/
def QB (v : Bb S) : Bb (S × A) := .mk (M.Q v) (isBdd_Q v.isBdd)

variable {M}

lemma abs_Q_le (v : Bb S) (x : S × A) : |M.Q v x| ≤ ‖M.cB‖ + M.γ * ‖v‖ := by
  refine (abs_add_le _ _).trans (add_le_add (M.cB.abs_apply_le x) ?_)
  rw [abs_mul, abs_of_nonneg M.γ_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd v.abs_apply_le) M.γ_nonneg

lemma klDiv_policyB_le (Z : Bb (S × A)) (s : S) :
    (klDiv (M.policyB Z s) M.μ).toReal ≤ 2 * ‖Z‖ := by
  rw [(M.isGibbs_policyB Z).2 s]
  exact toReal_klDiv_tilted_le (Z.isBdd.section_right s).1 fun a ↦ Z.abs_apply_le _

lemma norm_valueB_le (Z : Bb (S × A)) :
    ‖M.valueB Z‖ ≤ 1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * ‖Z‖) := by
  have hτ := M.τ_pos
  have hγ := M.γ_nonneg
  have h : ‖M.valueB Z‖ ≤ ‖M.cB‖ + M.γ * ‖M.valueB Z‖ + M.τ * (2 * ‖Z‖) := by
    refine Bb.norm_le (by positivity) fun s ↦ ?_
    rw [valueB_apply, V_eq (M.memPiMu_policyB Z)]
    refine (abs_add_le _ _).trans (add_le_add
      (abs_integral_le_of_bdd fun a ↦ abs_Q_le (M.valueB Z) (s, a)) ?_)
    rw [abs_mul, abs_of_pos hτ, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (klDiv_policyB_le Z s) hτ.le
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ M.one_sub_γ_pos]
  linarith

/-- `V^π_τ ≥ -‖c‖ / (1 - γ)` for `π ∈ Π_μ`, since the KL divergence is non-negative. -/
lemma le_V (Z : Bb (S × A)) (s : S) : -(1 / (1 - M.γ) * ‖M.cB‖) ≤ M.V (M.policyB Z) s := by
  have hV := isBdd_V (M.memPiMu_policyB Z)
  let F : S → ℝ := fun s ↦
    ∫ a, M.c (s, a) ∂M.policyB Z s + M.τ * (klDiv (M.policyB Z s) M.μ).toReal
  have hF0 : ∀ s, -‖M.cB‖ ≤ F s := fun s ↦ by
    have h1 := abs_le.1 (abs_integral_le_of_bdd (μ := M.policyB Z s) (g := fun a ↦ M.c (s, a))
      fun a ↦ M.cB.abs_apply_le (s, a))
    have h2 := mul_nonneg M.τ_pos.le (ENNReal.toReal_nonneg (a := klDiv (M.policyB Z s) M.μ))
    simp only [F]
    linarith [h1.1]
  have hW : ∀ s, M.V (M.policyB Z) s
      = F s + M.γ * ∫ s', M.V (M.policyB Z) s' ∂M.stateKernel (M.policyB Z) s := fun s ↦ by
    have hP : IsBdd fun a ↦ ∫ s', M.V (M.policyB Z) s' ∂M.P (s, a) :=
      ⟨(hV.1.stronglyMeasurable.integral_kernel (κ := M.P)).measurable.comp measurable_prodMk_left,
        _, fun a ↦ abs_integral_le_of_bdd (M.valueB Z).abs_apply_le⟩
    conv_lhs => rw [V_eq (M.memPiMu_policyB Z)]
    simp only [Q, F]
    rw [integral_add ((M.c_bdd.section_right s).integrable _) ((hP.const_mul _).integrable _),
      integral_const_mul, M.integral_stateKernel hV]
    ring
  have hFb : IsBdd F := by
    have : F = fun s ↦ M.V (M.policyB Z) s
        - M.γ * ∫ s', M.V (M.policyB Z) s' ∂M.stateKernel (M.policyB Z) s := by
      ext s; linarith [hW s]
    rw [this]
    exact hV.sub (IsBdd.const_mul ⟨(hV.1.stronglyMeasurable.integral_kernel
      (κ := M.stateKernel (M.policyB Z))).measurable, _,
      fun s ↦ abs_integral_le_of_bdd (M.valueB Z).abs_apply_le⟩ _)
  have h1 := M.resolvent (Measure.dirac s) hV hFb hW
  rw [integral_dirac' _ _ hV.1.stronglyMeasurable] at h1
  have h2 := integral_mono (integrable_const _) (hFb.integrable (M.occ (M.policyB Z) (.dirac s))) hF0
  rw [← h1] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
  rw [one_div, ← div_eq_inv_mul, neg_le, ← neg_le_neg_iff, neg_neg, ← neg_div,
    div_le_iff₀ M.one_sub_γ_pos]
  linarith

/-- `‖δV^{𝛑(Z)}_τ/δπ‖ ≤ 2 (‖c‖ + 2 τ ‖Z‖) / (1 - γ)`. -/
lemma norm_gradB_le (Z : Bb (S × A)) :
    ‖M.gradB Z‖ ≤ 2 * (1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * ‖Z‖)) := by
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  have hV := norm_valueB_le (M := M) Z
  set R := 1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * ‖Z‖) with hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hV
  have hRe : R = ‖M.cB‖ + 2 * M.τ * ‖Z‖ + M.γ * R := by rw [hR]; field_simp; ring
  refine Bb.norm_le (by linarith) fun x ↦ ?_
  have h1 := abs_Q_le (M := M) (M.valueB Z) x
  have h2 := (M.valueB Z).abs_apply_le x.1
  have h3 := Z.abs_apply_le x
  have h4 : |log (∫ a, exp (Z (x.1, a)) ∂M.μ)| ≤ ‖Z‖ :=
    abs_log_integral_exp_le (Z.isBdd.section_right x.1).1 fun a ↦ Z.abs_apply_le _
  have h5 : |M.τ * (Z x - log (∫ a, exp (Z (x.1, a)) ∂M.μ))| ≤ M.τ * (‖Z‖ + ‖Z‖) := by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h3 h4)) hτ.le
  have h6 := mul_le_mul_of_nonneg_left hV M.γ_nonneg
  rw [gradB_apply]
  rw [abs_le] at h1 h2 h5 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]

/-! ### Local Lipschitz continuity -/

/-- **Lemma 4.1**, for the value function. -/
theorem norm_valueB_sub_le (f g : Bb (S × A)) : ‖M.valueB f - M.valueB g‖
    ≤ 2 / (1 - M.γ) ^ 2 * (‖M.cB‖ + 2 * M.τ * (‖f‖ + ‖g‖)) * ‖f - g‖ := by
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  refine (convex_closedBall (0 : Bb (S × A)) (‖f‖ + ‖g‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun Z _ ↦ (M.hasFDerivAt_valueB Z).hasFDerivWithinAt) (fun Z hZ ↦ ?_)
    (by simp) (by simp)
  have hZ : ‖Z‖ ≤ ‖f‖ + ‖g‖ := by simpa using hZ
  calc ‖M.dvalueB Z‖ ≤ 1 / (1 - M.γ) * (2 * (1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * ‖Z‖))) :=
        (M.norm_dvalueB_le Z).trans
          (mul_le_mul_of_nonneg_left (norm_gradB_le Z) (one_div_nonneg.2 hγ.le))
    _ = 2 / (1 - M.γ) ^ 2 * (‖M.cB‖ + 2 * M.τ * ‖Z‖) := by field_simp
    _ ≤ _ := by gcongr

/-- **Lemma 4.1**, for the `Q`-function. -/
theorem norm_QB_sub_le (f g : Bb (S × A)) : ‖M.QB (M.valueB f) - M.QB (M.valueB g)‖
    ≤ 2 * M.γ / (1 - M.γ) ^ 2 * (‖M.cB‖ + 2 * M.τ * (‖f‖ + ‖g‖)) * ‖f - g‖ := by
  have h : ‖M.QB (M.valueB f) - M.QB (M.valueB g)‖ ≤ M.γ * ‖M.valueB f - M.valueB g‖ :=
    Bb.norm_le (mul_nonneg M.γ_nonneg (norm_nonneg _)) fun x ↦
      abs_Q_sub_le (M.valueB f).isBdd (M.valueB g).isBdd
        (fun s ↦ (M.valueB f - M.valueB g).abs_apply_le s) x
  refine h.trans ((mul_le_mul_of_nonneg_left (norm_valueB_sub_le f g) M.γ_nonneg).trans_eq ?_)
  ring

/-- The field of the mirror descent flow is Lipschitz on balls. -/
lemma exists_lipschitz_mdField (L : ℝ) :
    ∃ K : ℝ≥0, ∀ Z Z' : Bb (S × A), ‖Z‖ ≤ L → ‖Z'‖ ≤ L →
      ‖M.mdField Z - M.mdField Z'‖ ≤ K * ‖Z - Z'‖ := by
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  refine ⟨Real.toNNReal
    (2 * (2 / (1 - M.γ) ^ 2 * (‖M.cB‖ + 2 * M.τ * (L + L))) + M.τ), fun Z Z' hZ hZ' ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  refine (norm_mdField_sub_le Z Z').trans ?_
  rw [add_mul, mul_assoc 2]
  gcongr
  exact (norm_valueB_sub_le Z Z').trans (by gcongr)

/-! ### The a priori bound -/

/-- If `‖V^{π_t}_τ‖ ≤ R` along a solution on `[0, T]`, then
`‖Z_T‖ ≤ e^{-τT} ‖Z₀‖ + (1 - e^{-τT}) / τ (‖c‖ + (1 + γ) R)`. -/
lemma IsMDFlow.norm_le {T R : ℝ} {Z : ℝ → Bb (S × A)} (hT : 0 ≤ T)
    (hZ : M.IsMDFlow (Icc 0 T) Z) (hR : ∀ t ∈ Icc 0 T, ‖M.valueB (Z t)‖ ≤ R) :
    ‖Z T‖ ≤ exp (-M.τ * T) * ‖Z 0‖
      + (1 - exp (-M.τ * T)) / M.τ * (‖M.cB‖ + (1 + M.γ) * R) := by
  have hτ := M.τ_pos
  set D := ‖M.cB‖ + (1 + M.γ) * R with hD
  have he : ∀ t, HasDerivAt (fun t ↦ exp (M.τ * t)) (exp (M.τ * t) * M.τ) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul M.τ).exp
  -- `w = e^{τt} Z` satisfies `w' = -e^{τt} (Q - V)`
  have hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t ↦ exp (M.τ * t) • Z t)
      (exp (M.τ * t) • (M.mdField (Z t) + M.τ • Z t)) (Icc 0 T) t := fun t ht ↦ by
    refine ((he t).hasDerivWithinAt.smul (hZ t ht)).congr_deriv ?_
    rw [smul_add, smul_smul]
  have hb : ∀ t ∈ Icc 0 T, ‖M.mdField (Z t) + M.τ • Z t‖ ≤ D := fun t ht ↦ by
    have hR0 := (norm_nonneg _).trans (hR t ht)
    refine Bb.norm_le (by have := M.γ_nonneg; positivity) fun x ↦ ?_
    have h1 := abs_Q_le (M := M) (M.valueB (Z t)) x
    have h2 := (M.valueB (Z t)).abs_apply_le x.1
    have h3 := mul_le_mul_of_nonneg_left (hR t ht) M.γ_nonneg
    have h4 := hR t ht
    simp only [Bb.add_apply, Bb.smul_apply, mdField_apply]
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t ↦ exp (M.τ * t) • Z t) (a := 0) (b := T)
    (B := fun t ↦ ‖Z 0‖ + (exp (M.τ * t) - 1) / M.τ * D) (B' := fun t ↦ exp (M.τ * t) * D)
    (fun t ht ↦ (hw t ht).continuousWithinAt)
    (fun t ht ↦ (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (by simp)
    (fun t ↦ by
      refine (((((he t).sub_const 1).div_const M.τ).mul_const D).const_add ‖Z 0‖).congr_deriv ?_
      field_simp)
    (fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (hb t (Ico_subset_Icc_self ht)) (Real.exp_pos _).le)
    (right_mem_Icc.2 hT)
  simp only [norm_smul, Real.norm_eq_abs, Real.abs_exp] at key
  have h1 : exp (-M.τ * T) * exp (M.τ * T) = 1 := by rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left key (Real.exp_pos (-M.τ * T)).le
  rw [← mul_assoc, h1, one_mul] at h2
  refine h2.trans_eq ?_
  have h3 : exp (-M.τ * T) * ((exp (M.τ * T) - 1) / M.τ * D)
      = (exp (-M.τ * T) * exp (M.τ * T) - exp (-M.τ * T)) / M.τ * D := by ring
  rw [mul_add, h3, h1]

/-- Along the flow, `‖V^{π_t}_τ‖ ≤ max(‖V^{π_0}_τ‖, ‖v‖)` for every lower bound `v` of the value
functions. -/
lemma IsMDFlow.norm_valueB_le_max {T : ℝ} {Z : ℝ → Bb (S × A)} (hZ : M.IsMDFlow (Icc 0 T) Z)
    {r : ℝ} (hr : ∀ (Z : Bb (S × A)) s, -r ≤ M.V (M.policyB Z) s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖M.valueB (Z t)‖ ≤ max ‖M.valueB (Z 0)‖ r := by
  refine Bb.norm_le ((norm_nonneg _).trans (le_max_left _ _)) fun s ↦ abs_le.2 ⟨?_, ?_⟩
  · exact (neg_le_neg (le_max_right _ _)).trans (hr _ s)
  · exact (hZ.antitoneOn_V (convex_Icc 0 T) s (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1).trans
      ((le_of_abs_le ((M.valueB (Z 0)).abs_apply_le s)).trans (le_max_left _ _))

/-- The optimal value function `V^*_τ` as an element of `B_b(S)`. -/
def optVB [MeasurableSpace.CountablyGenerated A] (M : RegMDP S A) : Bb S := .mk M.optV M.isBdd_optV

/-- **Proposition 4.2** (a priori bound). -/
theorem apriori_bound [MeasurableSpace.CountablyGenerated A] {T : ℝ} {Z : ℝ → Bb (S × A)}
    (hZ : M.IsMDFlow (Ico 0 T) Z) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖Z t‖ ≤ exp (-M.τ * t) * ‖Z 0‖ + (1 - exp (-M.τ * t)) / M.τ
      * (‖M.cB‖ + (1 + M.γ) * max ‖M.valueB (Z 0)‖ ‖M.optVB‖) := by
  have hZ' := hZ.mono (Icc_subset_Ico_right ht.2 : Icc 0 t ⊆ Ico 0 T)
  exact hZ'.norm_le ht.1 fun r hr ↦ hZ'.norm_valueB_le_max (fun Z s ↦
    (neg_le_of_abs_le (M.optVB.abs_apply_le s)).trans (optV_le_V (M.memPiMu_policyB Z) s)) hr

/-- A bound for solutions on `[0, T]` which depends neither on `T` nor on `V^*_τ`. -/
lemma IsMDFlow.norm_le_const {T : ℝ} {Z : ℝ → Bb (S × A)} (hT : 0 ≤ T)
    (hZ : M.IsMDFlow (Icc 0 T) Z) : ‖Z T‖ ≤ ‖Z 0‖
      + 1 / M.τ * (‖M.cB‖ + (1 + M.γ) * max ‖M.valueB (Z 0)‖ (1 / (1 - M.γ) * ‖M.cB‖)) := by
  have hτ := M.τ_pos
  have hγ := M.γ_nonneg
  refine (hZ.norm_le hT fun t ht ↦ hZ.norm_valueB_le_max le_V ht).trans ?_
  have h1 : exp (-M.τ * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 := (Real.exp_pos (-M.τ * T)).le
  have h3 : 0 ≤ max ‖M.valueB (Z 0)‖ (1 / (1 - M.γ) * ‖M.cB‖) :=
    (norm_nonneg _).trans (le_max_left _ _)
  gcongr
  · exact mul_le_of_le_one_left (norm_nonneg _) h1
  · linarith

/-! ### Global well-posedness -/

/-- **Theorem 2.7**, first part. For every `Z₀ ∈ B_b(S × A)`, the mirror descent flow (2.10) has
exactly one solution `Z` on `[0, ∞)` with `Z 0 = Z₀`. -/
theorem exists_unique_mdFlow (Z₀ : Bb (S × A)) : ∃ Z, (Z 0 = Z₀ ∧ M.IsMDFlow (Ici 0) Z) ∧
    ∀ Z', Z' 0 = Z₀ → M.IsMDFlow (Ici 0) Z' → EqOn Z' Z (Ici 0) := by
  set L := ‖Z₀‖
    + 1 / M.τ * (‖M.cB‖ + (1 + M.γ) * max ‖M.valueB Z₀‖ (1 / (1 - M.γ) * ‖M.cB‖)) with hL
  have hap : ∀ (T : ℝ) (Z : ℝ → Bb (S × A)), 0 ≤ T → Z 0 = Z₀ → M.IsMDFlow (Icc 0 T) Z →
      ‖Z T‖ ≤ L := fun T Z hT h0 hZ ↦ by
    have := hZ.norm_le_const hT
    rwa [h0] at this
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hap 0 (fun _ ↦ Z₀) le_rfl rfl fun t ht ↦ by
    rw [Icc_self]; exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton)
  obtain ⟨K, hK⟩ := exists_lipschitz_mdField (M := M) (L + 1)
  have hc : ∀ Z : Bb (S × A), ‖Z.clamp (L + 1)‖ ≤ L + 1 := Bb.norm_clamp_le (by linarith)
  -- the field, truncated to the ball of radius `L + 1`
  let G : Bb (S × A) → Bb (S × A) := fun Z ↦ M.mdField (Z.clamp (L + 1))
  have hGK : LipschitzWith K G := LipschitzWith.of_dist_le_mul fun Z Z' ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hK _ _ (hc Z) (hc Z')).trans
      (mul_le_mul_of_nonneg_left (Bb.norm_clamp_sub_le _ Z Z') K.2)
  have hGB : ∀ Z, ‖G Z‖ ≤ (⟨‖M.mdField 0‖ + K * (L + 1), by positivity⟩ : ℝ≥0) := fun Z ↦ by
    have h1 := hK (Z.clamp (L + 1)) 0 (hc Z) (by simp; linarith)
    rw [sub_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left (hc Z) K.2
    calc ‖G Z‖ = ‖M.mdField 0 + (G Z - M.mdField 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖M.mdField 0‖ + K * (L + 1) := (norm_add_le _ _).trans (by gcongr; exact h1.trans h2)
  obtain ⟨Z, h0, hZ⟩ := exists_global_of_bound (F := M.mdField) (lt_add_one L) hGB hGK
    (fun Z hZ ↦ by simp only [G]; rw [Bb.clamp_eq_self hZ]) hap
  refine ⟨Z, ⟨h0, hZ⟩, fun Z' h0' hZ' t ht ↦ ?_⟩
  have hball : ∀ {Y : ℝ → Bb (S × A)}, Y 0 = Z₀ → M.IsMDFlow (Ici 0) Y →
      ∀ r ∈ Icc 0 t, Y r ∈ Metric.closedBall (0 : Bb (S × A)) (L + 1) := fun hY0 hY r hr ↦ by
    have := hap r _ hr.1 hY0 (hY.mono Icc_subset_Ici_self)
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  refine IsSolution.eqOn (F := M.mdField) (K := K) (LipschitzOnWith.of_dist_le_mul
    fun Z hZ Z' hZ' ↦ ?_) (h0'.trans h0.symm) (hZ'.mono Icc_subset_Ici_self)
    (IsMDFlow.mono hZ Icc_subset_Ici_self) (hball h0' hZ') (hball h0 hZ) ⟨ht, le_rfl⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hK _ _ (by simpa using hZ) (by simpa using hZ')

end RegMDP

end FisherRaoMDP
