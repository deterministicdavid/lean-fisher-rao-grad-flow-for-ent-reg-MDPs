module

public import FisherRaoMDP.Defs

/-!
# Discounted telescoping along trajectories

One-step identities under `ℙ^π_s` (`eq:markov_like` in the paper) and their iteration. The main
results are `RegMDP.le_value`: a bounded `v` with `v(s) ≤ ∫ Q_v(s, a) m(da) + τ KL(m | μ)` for all
`s` and `m` satisfies `v ≤ V^π_τ` for every policy `π`; and `RegMDP.value_stationary_eq`: if
equality holds along a kernel `κ` with bounded divergence from `μ`, then `v` is the value function
of `κ`.

Everything is phrased through `KL ∈ [0, ∞]` rather than log-densities, so that no absolute
continuity or integrability assumption on `π` is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Preorder Filter Topology
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

/-! ### Real sequences -/

lemma le_tsum_of_step {x r : ℕ → ℝ} (h : ∀ n, x n ≤ r n + x (n + 1)) (hx : Tendsto x atTop (𝓝 0))
    (hr : Summable r) : x 0 ≤ ∑' n, r n := by
  have hN : ∀ N, x 0 ≤ ∑ n ∈ range N, r n + x N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ]; linarith [h N]
  simpa using ge_of_tendsto' (hr.hasSum.tendsto_sum_nat.add hx) hN

lemma eq_tsum_of_step {x r : ℕ → ℝ} (h : ∀ n, x n = r n + x (n + 1)) (hx : Tendsto x atTop (𝓝 0))
    (hr : Summable r) : x 0 = ∑' n, r n := by
  refine le_antisymm (le_tsum_of_step (fun n ↦ (h n).le) hx hr) ?_
  have := le_tsum_of_step (x := fun n ↦ -x n) (r := fun n ↦ -r n)
    (fun n ↦ by linarith [h n]) (by simpa using hx.neg) hr.neg
  rw [tsum_neg] at this
  linarith

lemma coe_add_coe_ennreal {a : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞) :
    (a : EReal) + (b : EReal) = ((a + b.toReal : ℝ) : EReal) := by
  rw [EReal.coe_add, EReal.coe_ennreal_toReal hb]

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable (M : RegMDP S A) (π : Policy S A)

/-! ### One-step identities -/

lemma map_trajMeasure_zero (s : S) :
    (M.trajMeasure π s).map (fun ω ↦ ω 0) = Measure.dirac s ⊗ₘ π.init := by
  have h : (M.trajMeasure π s).map (hist 0)
      = (Measure.dirac s ⊗ₘ π.init).map (MeasurableEquiv.piUnique fun _ : Iic 0 ↦ S × A).symm := by
    rw [trajMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have h' : (fun ω : ℕ → S × A ↦ ω 0)
      = (fun x : Iic 0 → S × A ↦ x ⟨0, mem_Iic.2 le_rfl⟩) ∘ hist 0 := rfl
  rw [h', ← Measure.map_map (by fun_prop) (by fun_prop), h,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

lemma integral_zero (s : S) {F : S × A → ℝ} (hF : IsBdd F) :
    ∫ ω, F (ω 0) ∂M.trajMeasure π s = ∫ a, F (s, a) ∂π.init s := by
  obtain ⟨hm, C, hC⟩ := hF
  have h1 := integral_map (μ := M.trajMeasure π s) (φ := fun ω ↦ ω 0) (f := F)
    (measurable_pi_apply 0).aemeasurable
    hm.aestronglyMeasurable
  rw [← h1, map_trajMeasure_zero, Measure.integral_compProd (integrable_of_bdd hm hC),
    integral_dirac' _ _ (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := π.init))]

lemma integral_step (s : S) (n : ℕ) {F : (Iic n → S × A) × (S × A) → ℝ} (hF : IsBdd F) :
    ∫ ω, F (hist n ω, ω (n + 1)) ∂M.trajMeasure π s
      = ∫ ω, ∫ s', ∫ a, F (hist n ω, (s', a)) ∂π.step n (hist n ω, s') ∂M.P (ω n)
          ∂M.trajMeasure π s := by
  obtain ⟨hm, C, hC⟩ := hF
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ S × A) (μ₀ := Measure.dirac s ⊗ₘ π.init) (κ := M.stepKernel π) (a := n)
  have h1 := integral_map (μ := M.trajMeasure π s)
    (φ := fun ω ↦ (hist n ω, ω (n + 1))) (f := F) (by fun_prop) hm.aestronglyMeasurable
  have h2 : ∀ h : Iic n → S × A, ∫ y, F (h, y) ∂M.stepKernel π n h
      = ∫ s', ∫ a, F (h, (s', a)) ∂π.step n (h, s') ∂M.P (h ⟨n, mem_Iic.2 le_rfl⟩) := fun h ↦
    ProbabilityTheory.integral_compProd
      (integrable_of_bdd (μ := M.stepKernel π n h) (hm.comp measurable_prodMk_left) fun _ ↦ hC _)
  rw [← h1, trajMeasure, ← key, Measure.integral_compProd (integrable_of_bdd hm hC),
    integral_map (by fun_prop) (hm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := M.stepKernel π n)).aestronglyMeasurable]
  simp_rw [h2]
  rfl

/-- `s_{n+1}` is distributed according to `P(· | s_n, a_n)`. -/
lemma integral_transition (s : S) (n : ℕ) {u : S → ℝ} (hu : IsBdd u) :
    ∫ ω, u (ω (n + 1)).1 ∂M.trajMeasure π s = ∫ ω, ∫ s', u s' ∂M.P (ω n) ∂M.trajMeasure π s := by
  obtain ⟨hm, C, hC⟩ := hu
  simpa using M.integral_step π s n (F := fun x ↦ u x.2.1) ⟨by fun_prop, C, fun x ↦ hC _⟩

lemma isBdd_integral_actionLaw (n : ℕ) {g : S × A → ℝ} (hg : IsBdd g) :
    IsBdd fun ω : ℕ → S × A ↦ ∫ a, g ((ω n).1, a) ∂π.actionLaw n ω := by
  obtain ⟨hm, C, hC⟩ := hg
  refine ⟨?_, C, fun ω ↦ abs_integral_le_of_bdd fun a ↦ hC _⟩
  cases n with
  | zero =>
    have h := (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := π.init)).measurable
    exact h.comp (f := fun ω : ℕ → S × A ↦ (ω 0).1) (by fun_prop)
  | succ n =>
    have h := ((hm.comp (f := fun x : ((Iic n → S × A) × S) × A ↦ (x.1.2, x.2))
      (by fun_prop)).stronglyMeasurable.integral_kernel_prod_right' (κ := π.step n)).measurable
    exact h.comp (f := fun ω : ℕ → S × A ↦ (hist n ω, (ω (n + 1)).1)) (by fun_prop)

/-- `a_n` is distributed according to `π_n(· | h_n)`. -/
lemma integral_action (s : S) (n : ℕ) {g : S × A → ℝ} (hg : IsBdd g) :
    ∫ ω, g (ω n) ∂M.trajMeasure π s
      = ∫ ω, ∫ a, g ((ω n).1, a) ∂π.actionLaw n ω ∂M.trajMeasure π s := by
  obtain ⟨hm, C, hC⟩ := hg
  cases n with
  | zero =>
    have h : IsBdd fun x : S × A ↦ ∫ a, g (x.1, a) ∂π.init x.1 :=
      ⟨(hm.stronglyMeasurable.integral_kernel_prod_right' (κ := π.init)).measurable.comp
        measurable_fst, C, fun x ↦ abs_integral_le_of_bdd fun a ↦ hC _⟩
    simp only [Policy.actionLaw]
    rw [M.integral_zero π s ⟨hm, C, hC⟩, M.integral_zero π s h]
    simp
  | succ n =>
    have h : IsBdd fun x : (Iic n → S × A) × (S × A) ↦
        ∫ a, g (x.2.1, a) ∂π.step n (x.1, x.2.1) := by
      refine ⟨?_, C, fun x ↦ abs_integral_le_of_bdd fun a ↦ hC _⟩
      have h := ((hm.comp (f := fun x : ((Iic n → S × A) × S) × A ↦ (x.1.2, x.2))
        (by fun_prop)).stronglyMeasurable.integral_kernel_prod_right' (κ := π.step n)).measurable
      exact h.comp (f := fun x : (Iic n → S × A) × (S × A) ↦ (x.1, x.2.1)) (by fun_prop)
    simp only [Policy.actionLaw]
    rw [M.integral_step π s n (F := fun x ↦ g x.2) ⟨by fun_prop, C, fun x ↦ hC _⟩,
      M.integral_step π s n h]
    simp

/-- Expected objective at time `n`. -/
lemma integral_objective (s : S) (n : ℕ) {v : S → ℝ} (hv : IsBdd v)
    (hk : Measurable (M.klCost π n)) (hfin : ∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s ≠ ∞) :
    Integrable (fun ω ↦ ∫ a, M.Q v ((ω n).1, a) ∂π.actionLaw n ω + M.τ * (M.klCost π n ω).toReal)
      (M.trajMeasure π s) ∧
    ∫ ω, (∫ a, M.Q v ((ω n).1, a) ∂π.actionLaw n ω + M.τ * (M.klCost π n ω).toReal)
        ∂M.trajMeasure π s
      = ∫ ω, M.c (ω n) ∂M.trajMeasure π s + M.γ * ∫ ω, v (ω (n + 1)).1 ∂M.trajMeasure π s
        + M.τ * (∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s).toReal := by
  obtain ⟨hm1, C1, hC1⟩ := isBdd_integral_actionLaw π n (isBdd_Q (M := M) hv)
  have i1 := integrable_of_bdd (μ := M.trajMeasure π s) hm1 hC1
  have i2 := (integrable_toReal_of_lintegral_ne_top hk.aemeasurable hfin).const_mul M.τ
  refine ⟨i1.add i2, ?_⟩
  obtain ⟨hcm, D, hD⟩ := M.c_bdd
  have i3 : Integrable (fun ω : ℕ → S × A ↦ M.c (ω n)) (M.trajMeasure π s) :=
    integrable_of_bdd (by fun_prop) fun ω ↦ hD _
  have i4 : Integrable (fun ω : ℕ → S × A ↦ M.γ * ∫ s', v s' ∂M.P (ω n)) (M.trajMeasure π s) := by
    obtain ⟨hvm, C, hC⟩ := hv
    refine (integrable_of_bdd (C := C) ?_ fun ω ↦ abs_integral_le_of_bdd hC).const_mul _
    exact (hvm.stronglyMeasurable.integral_kernel (κ := M.P)).measurable.comp
      (measurable_pi_apply n)
  rw [integral_add i1 i2, ← M.integral_action π s n (isBdd_Q hv), integral_const_mul,
    integral_toReal hk.aemeasurable (ae_lt_top hk hfin), M.integral_transition π s n hv]
  simp only [Q]
  rw [integral_add i3 i4, integral_const_mul]

/-! ### The value function as a series -/

lemma value_eq_series (hk : ∀ n, Measurable (M.klCost π n)) (s : S) :
    M.value π s = ((∑' n, M.γ ^ n * ∫ ω, M.c (ω n) ∂M.trajMeasure π s : ℝ) : EReal)
      + ((∑' n, ENNReal.ofReal (M.γ ^ n * M.τ) * ∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s : ℝ≥0∞) :
        EReal) := by
  obtain ⟨hcm, D, hD⟩ := M.c_bdd
  have hi : ∀ n, Integrable (fun ω : ℕ → S × A ↦ M.γ ^ n * M.c (ω n)) (M.trajMeasure π s) :=
    fun n ↦ (integrable_of_bdd (by fun_prop) fun ω ↦ hD _).const_mul _
  have hs : Summable fun n ↦ ∫ ω, ‖M.γ ^ n * M.c (ω n)‖ ∂M.trajMeasure π s := by
    refine .of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right D)
    refine le_of_abs_le (abs_integral_le_of_bdd fun ω ↦ ?_)
    rw [abs_norm, norm_mul, Real.norm_of_nonneg (pow_nonneg M.γ_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hD _) (pow_nonneg M.γ_nonneg n)
  rw [value, ← integral_tsum_of_summable_integral_norm hi hs,
    lintegral_tsum fun n ↦ ((hk n).const_mul _).aemeasurable]
  simp_rw [integral_const_mul, lintegral_const_mul _ (hk _)]

lemma summable_cost (s : S) :
    Summable fun n ↦ M.γ ^ n * ∫ ω, M.c (ω n) ∂M.trajMeasure π s := by
  obtain ⟨hcm, D, hD⟩ := M.c_bdd
  refine .of_norm_bounded ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right D)
    fun n ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg M.γ_nonneg n)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd fun ω ↦ hD _) (pow_nonneg M.γ_nonneg n)

lemma tendsto_discounted (s : S) {v : S → ℝ} (hv : IsBdd v) :
    Tendsto (fun n ↦ M.γ ^ n * ∫ ω, v (ω n).1 ∂M.trajMeasure π s) atTop (𝓝 0) := by
  obtain ⟨-, C, hC⟩ := hv
  refine squeeze_zero_norm (a := fun n ↦ M.γ ^ n * C) (fun n ↦ ?_) (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).mul_const C)
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg M.γ_nonneg n)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd fun ω ↦ hC _) (pow_nonneg M.γ_nonneg n)

/-! ### Iteration -/

/-- The common part of the two comparison theorems: `hstep` compares `v(s_n)` in expectation with
the objective at time `n`, whenever the KL term there is integrable. -/
lemma compare_value (R : ℝ → ℝ → Prop) (hR0 : R 0 0)
    (hRmul : ∀ a b t, 0 ≤ t → R a b → R (t * a) (t * b))
    (hRsum : ∀ x r : ℕ → ℝ, (∀ n, R (x n) (r n + x (n + 1))) → Tendsto x atTop (𝓝 0) →
      Summable r → R (x 0) (∑' n, r n))
    (hk : ∀ n, Measurable (M.klCost π n)) {v : S → ℝ} (hv : IsBdd v) (s : S)
    (hstep : ∀ n, ∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s ≠ ∞ →
      R (∫ ω, v (ω n).1 ∂M.trajMeasure π s)
        (∫ ω, (∫ a, M.Q v ((ω n).1, a) ∂π.actionLaw n ω + M.τ * (M.klCost π n ω).toReal)
          ∂M.trajMeasure π s))
    (hT : ∑' n, ENNReal.ofReal (M.γ ^ n * M.τ) * ∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s ≠ ∞) :
    ∃ x : ℝ, M.value π s = x ∧ R (v s) x := by
  set K : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s with hK
  have hTn : ∀ n, ENNReal.ofReal (M.γ ^ n * M.τ) * K n ≠ ∞ := _root_.ne_top_of_tsum_ne_top hT
  have hs1 := M.summable_cost π s
  have hs2 := ENNReal.summable_toReal hT
  refine ⟨_, (M.value_eq_series π hk s).trans (coe_add_coe_ennreal hT), ?_⟩
  rw [ENNReal.tsum_toReal_eq hTn, ← hs1.tsum_add hs2]
  have h0 : v s = M.γ ^ 0 * ∫ ω, v (ω 0).1 ∂M.trajMeasure π s := by
    obtain ⟨hvm, C, hC⟩ := hv
    rw [M.integral_zero π s (F := fun x ↦ v x.1) ⟨by fun_prop, C, fun x ↦ hC _⟩]
    simp
  rw [h0]
  refine hRsum (fun n ↦ M.γ ^ n * ∫ ω, v (ω n).1 ∂M.trajMeasure π s) _ (fun n ↦ ?_)
    (M.tendsto_discounted π s hv) (hs1.add hs2)
  have hγ := pow_nonneg M.γ_nonneg n
  rcases hγ.eq_or_lt with h | h
  · simp only [pow_succ, ← h]
    simpa using hR0
  · have hfin : K n ≠ ∞ := fun h' ↦ hTn n (by
      rw [h', ENNReal.mul_top (by simpa using mul_pos h M.τ_pos)])
    have := hRmul _ _ _ hγ (hstep n hfin)
    rw [(M.integral_objective π s n hv (hk n) hfin).2] at this
    convert this using 1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hγ M.τ_pos.le), pow_succ]
    ring

/-- If `v ≤ ∫ Q_v(s, a) m(da) + τ KL(m | μ)` for all `s` and all `m ∈ 𝒫(A)`, then `v ≤ V^π_τ`. -/
theorem le_value (hk : ∀ n, Measurable (M.klCost π n)) {v : S → ℝ} (hv : IsBdd v)
    (h : ∀ s (m : Measure A) [IsProbabilityMeasure m],
      (v s : EReal) ≤ regObj M.τ M.μ (fun a ↦ M.Q v (s, a)) m) (s : S) :
    (v s : EReal) ≤ M.value π s := by
  by_cases hT : ∑' n, ENNReal.ofReal (M.γ ^ n * M.τ)
      * ∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s = ∞
  · rw [M.value_eq_series π hk s, hT, EReal.coe_ennreal_top, EReal.coe_add_top]
    exact le_top
  · have hstep : ∀ n, ∫⁻ ω, M.klCost π n ω ∂M.trajMeasure π s ≠ ∞ →
        ∫ ω, v (ω n).1 ∂M.trajMeasure π s
          ≤ ∫ ω, (∫ a, M.Q v ((ω n).1, a) ∂π.actionLaw n ω + M.τ * (M.klCost π n ω).toReal)
            ∂M.trajMeasure π s := fun n hfin ↦ by
      obtain ⟨hvm, C, hC⟩ := hv
      refine integral_mono_ae (integrable_of_bdd (by fun_prop) fun ω ↦ hC _)
        (M.integral_objective π s n ⟨hvm, C, hC⟩ (hk n) hfin).1 ?_
      filter_upwards [ae_lt_top (hk n) hfin] with ω hω
      have := h (ω n).1 (π.actionLaw n ω)
      rw [regObj_of_ne_top M.τ_pos hω.ne] at this
      exact_mod_cast this
    obtain ⟨x, hx, hle⟩ := M.compare_value π (· ≤ ·) le_rfl
      (fun a b t ht hab ↦ mul_le_mul_of_nonneg_left hab ht) (fun x r ↦ le_tsum_of_step) hk hv s
      hstep hT
    rw [hx]
    exact_mod_cast hle

/-- If `v = ∫ Q_v(s, a) κ(da | s) + τ KL(κ(· | s) | μ)` for all `s`, and the divergence is bounded,
then `v` is the value function of the stationary policy `κ`. -/
theorem value_stationary_eq (κ : Kernel S A) [IsMarkovKernel κ]
    (hk : Measurable fun s ↦ klDiv (κ s) M.μ) {D : ℝ} (hfin : ∀ s, klDiv (κ s) M.μ ≠ ∞)
    (hD : ∀ s, (klDiv (κ s) M.μ).toReal ≤ D) {v : S → ℝ} (hv : IsBdd v)
    (h : ∀ s, v s = ∫ a, M.Q v (s, a) ∂κ s + M.τ * (klDiv (κ s) M.μ).toReal) (s : S) :
    M.value (.stationary κ) s = v s := by
  have hcost : ∀ n ω, M.klCost (.stationary κ) n ω = klDiv (κ (ω n).1) M.μ := fun n ω ↦ by
    rw [klCost, Policy.actionLaw_stationary]
  have hk' : ∀ n, Measurable (M.klCost (.stationary κ) n) := fun n ↦ by
    simp_rw [funext (hcost n)]
    exact hk.comp (f := fun ω : ℕ → S × A ↦ (ω n).1) (by fun_prop)
  have hle : ∀ n, ∫⁻ ω, M.klCost (.stationary κ) n ω ∂M.trajMeasure (.stationary κ) s
      ≤ ENNReal.ofReal D := fun n ↦ by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal D) fun ω ↦ ?_).trans_eq (by simp)
    rw [hcost]
    exact (ENNReal.le_ofReal_iff_toReal_le (hfin _) ((ENNReal.toReal_nonneg).trans (hD s))).2 (hD _)
  have hT : ∑' n, ENNReal.ofReal (M.γ ^ n * M.τ)
      * ∫⁻ ω, M.klCost (.stationary κ) n ω ∂M.trajMeasure (.stationary κ) s ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum fun n ↦ mul_le_mul_right (hle n) _)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    exact ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right M.τ).tsum_ofReal_ne_top
  have hstep : ∀ n, ∫ ω, v (ω n).1 ∂M.trajMeasure (.stationary κ) s
      = ∫ ω, (∫ a, M.Q v ((ω n).1, a) ∂(Policy.stationary κ).actionLaw n ω
          + M.τ * (M.klCost (.stationary κ) n ω).toReal) ∂M.trajMeasure (.stationary κ) s :=
    fun n ↦ by simp only [hcost, Policy.actionLaw_stationary, ← h]
  obtain ⟨x, hx, heq⟩ := M.compare_value (.stationary κ) (· = ·) rfl
    (fun a b t _ hab ↦ by rw [hab]) (fun x r ↦ eq_tsum_of_step) hk' hv s (fun n _ ↦ hstep n) hT
  rw [hx, heq]

end RegMDP

end FisherRaoMDP
