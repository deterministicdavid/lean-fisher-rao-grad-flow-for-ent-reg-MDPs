module

public import FisherRaoMDP.Bellman
public import FisherRaoMDP.KLMeasurable
public import FisherRaoMDP.Telescope

/-!
# Bellman equations for entropy-regularised MDPs

The two results of Appendix B of the paper.

* `RegMDP.on_policy` (Lemma B.2): for `π ∈ Π_μ`, the value function `V^π_τ` is the unique bounded
  solution of the on-policy Bellman equation.
* `RegMDP.dpp` (Theorem B.1, dynamic programming principle): the optimal value function `V^*_τ` is
  the unique bounded solution of the Bellman equation, it is given by the soft-min formula, and
  `π^*_τ(da | s) = exp (-(Q^*_τ(s, a) - V^*_τ(s)) / τ) μ(da)` is an optimal policy.

Here "bounded" means bounded and measurable, as in `B_b(S)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

/-- If `κ(da | s) ∝ exp (f(s, a)) η(da | s)` with `f ∈ B_b(S × A)`, then `KL(κ(· | s) | η(· | s))`
is finite, and it is measurable and bounded in `s`. For `η = μ` this applies to all `κ ∈ Π_μ`. -/
lemma klDiv_of_tilted {κ η : Kernel S A} [IsMarkovKernel κ] [IsMarkovKernel η]
    {f : S × A → ℝ} (hf : IsBdd f) (hκ : ∀ s, κ s = (η s).tilted fun a ↦ f (s, a)) :
    (∀ s, klDiv (κ s) (η s) ≠ ∞) ∧ (Measurable fun s ↦ klDiv (κ s) (η s)) ∧
      IsBdd fun s ↦ (klDiv (κ s) (η s)).toReal := by
  obtain ⟨hm, C, hC⟩ := hf
  have hg : ∀ s, Measurable fun a ↦ f (s, a) := fun s ↦ by fun_prop
  have hfin : ∀ s, klDiv (κ s) (η s) ≠ ∞ := fun s ↦ by
    rw [hκ]; exact klDiv_tilted_ne_top (hg s) fun a ↦ hC _
  have hreal : ∀ s, (klDiv (κ s) (η s)).toReal
      = ∫ a, f (s, a) ∂κ s - log (∫ a, exp (f (s, a)) ∂η s) := fun s ↦ by
    rw [hκ, toReal_klDiv_tilted (hg s) fun a ↦ hC _, integral_llr_tilted (hg s) fun a ↦ hC _]
  have h1 : Measurable fun s ↦ ∫ a, exp (f (s, a)) ∂η s :=
    ((by fun_prop : Measurable fun x : S × A ↦ exp (f x)).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := η)).measurable
  have h2 : Measurable fun s ↦ (klDiv (κ s) (η s)).toReal := by
    simp_rw [hreal]
    exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.sub h1.log
  refine ⟨hfin, ?_, h2, 2 * C, fun s ↦ ?_⟩
  · simpa only [ENNReal.ofReal_toReal (hfin _)] using h2.ennreal_ofReal
  · rw [abs_of_nonneg ENNReal.toReal_nonneg, hκ]
    exact toReal_klDiv_tilted_le (hg s) fun a ↦ hC _

/-- `ω ↦ KL(π_n(· | h_n) | μ)` is measurable for every policy. -/
lemma measurable_klCost [MeasurableSpace.CountablyGenerated A] (M : RegMDP S A) (π : Policy S A)
    (n : ℕ) : Measurable (M.klCost π n) := by
  cases n with
  | zero =>
    exact (measurable_klDiv_kernel π.init (Kernel.const S M.μ)).comp
      (f := fun ω : ℕ → S × A ↦ (ω 0).1) (by fun_prop)
  | succ n =>
    exact (measurable_klDiv_kernel (π.step n) (Kernel.const _ M.μ)).comp
      (f := fun ω : ℕ → S × A ↦ (hist n ω, (ω (n + 1)).1)) (by fun_prop)

/-- **Lemma B.2** (on-policy Bellman equation). Let `π ∈ Π_μ`, that is, `π(da | s) ∝
exp (f(s, a)) μ(da)` for some `f ∈ B_b(S × A)`. Then `V^π_τ` is real-valued, bounded and measurable,
and it is the unique function in `B_b(S)` satisfying
`v(s) = ∫ (c(s, a) + τ ln (dπ/dμ)(a | s) + γ ∫ v(s') P(ds' | s, a)) π(da | s)`. -/
theorem on_policy (M : RegMDP S A) (κ : Kernel S A) [IsMarkovKernel κ] {f : S × A → ℝ}
    (hf : IsBdd f) (hκ : ∀ s, κ s = M.μ.tilted fun a ↦ f (s, a)) :
    ∃ v : S → ℝ, IsBdd v ∧ (∀ s, M.value (.stationary κ) s = v s) ∧
      ∀ u, IsBdd u → (M.PolicyBellman κ u ↔ u = v) := by
  obtain ⟨hfin, hmeas, hbdd⟩ := klDiv_of_tilted (η := Kernel.const S M.μ) hf hκ
  obtain ⟨v, hv, hfix, huniq⟩ := M.exists_unique_policyOp κ hbdd
  obtain ⟨-, D, hD⟩ := hbdd
  refine ⟨v, hv, M.value_stationary_eq κ hmeas hfin (fun s ↦ le_of_abs_le (hD s)) hv
    fun s ↦ (congrFun hfix s).symm, fun u hu ↦ ?_⟩
  rw [policyBellman_iff hf hκ hu]
  exact ⟨huniq u hu, fun h ↦ h ▸ hfix⟩

/-- **Theorem B.1** (dynamic programming principle). There is `v ∈ B_b(S)` such that
* `V^*_τ = v`, where the infimum defining `V^*_τ` is over all history-dependent policies;
* `v` is the unique solution in `B_b(S)` of the Bellman equation
  `v(s) = inf_{m ∈ 𝒫(A)} (∫ (c(s, a) + γ ∫ v(s') P(ds' | s, a)) m(da) + τ KL(m | μ))`;
* `v(s) = -τ ln ∫ exp (-Q_v(s, a) / τ) μ(da)`;
* the stationary policy `π^*(da | s) = exp (-(Q_v(s, a) - v(s)) / τ) μ(da)` is optimal.

The assumption on `A` holds for every Polish space with its Borel σ-algebra. -/
theorem dpp [MeasurableSpace.CountablyGenerated A] (M : RegMDP S A) :
    ∃ v : S → ℝ, IsBdd v ∧ (∀ s, M.optValue s = v s) ∧
      M.Bellman v ∧ (∀ u, IsBdd u → M.Bellman u → u = v) ∧
      (∀ s, v s = -M.τ * log (∫ a, exp (-M.τ⁻¹ * M.Q v (s, a)) ∂M.μ)) ∧
      ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
        (∀ s, κ s = M.μ.withDensity fun a ↦
          ENNReal.ofReal (exp (-(M.Q v (s, a) - v s) / M.τ))) ∧
        ∀ s, M.value (.stationary κ) s = M.optValue s := by
  obtain ⟨v, hv, hB, huniq⟩ := M.exists_unique_bellman
  have hfix : ∀ s, softmin M.τ M.μ (fun a ↦ M.Q v (s, a)) = v s :=
    congrFun ((bellman_iff hv).1 hB)
  obtain ⟨hQm, C, hC⟩ := isBdd_Q (M := M) hv
  have hq : ∀ s, Measurable fun a ↦ M.Q v (s, a) := fun s ↦ by fun_prop
  -- the candidate optimal policy
  have hf : IsBdd fun x : S × A ↦ -M.τ⁻¹ * M.Q v x := ⟨by fun_prop, _, bdd_scale hC⟩
  let κ : Kernel S A := gibbsKernel M.μ _ hf.1
  have hκM : IsMarkovKernel κ := isMarkovKernel_gibbsKernel M.μ hf
  have hκ : ∀ s, κ s = M.μ.tilted fun a ↦ -M.τ⁻¹ * M.Q v (s, a) := fun s ↦ rfl
  have hval : ∀ s, M.value (.stationary κ) s = v s := by
    obtain ⟨hfin, hmeas, -, D, hD⟩ := klDiv_of_tilted (η := Kernel.const S M.μ) hf hκ
    refine M.value_stationary_eq κ hmeas hfin (fun s ↦ le_of_abs_le (hD s)) hv fun s ↦ ?_
    rw [hκ, integral_tilted_add_klDiv M.τ_pos (hq s) fun a ↦ hC _, hfix]
  -- no policy does better
  have hle : ∀ (π : Policy S A) s, (v s : EReal) ≤ M.value π s := fun π ↦ by
    refine M.le_value π (M.measurable_klCost π) hv fun s m _ ↦ ?_
    rw [← hfix]
    exact softmin_le_regObj M.τ_pos (hq s) fun a ↦ hC _
  have hopt : ∀ s, M.optValue s = v s := fun s ↦
    le_antisymm ((iInf_le _ _).trans_eq (hval s)) (le_iInf fun π ↦ hle π s)
  refine ⟨v, hv, hopt, hB, huniq, fun s ↦ (hfix s).symm, κ, hκM, fun s ↦ ?_,
    fun s ↦ (hval s).trans (hopt s).symm⟩
  -- the density of the optimal policy
  rw [hκ, Measure.tilted]
  congr 1 with a
  congr 1
  have hpos : 0 < ∫ a, exp (-M.τ⁻¹ * M.Q v (s, a)) ∂M.μ :=
    integral_exp_pos_of_bdd (by fun_prop) (bdd_scale fun a ↦ hC (s, a))
  have hτ := M.τ_pos.ne'
  rw [← hfix s, softmin]
  generalize ∫ a, exp (-M.τ⁻¹ * M.Q v (s, a)) ∂M.μ = I at hpos ⊢
  have h : -(M.Q v (s, a) - -M.τ * log I) / M.τ = -M.τ⁻¹ * M.Q v (s, a) - log I := by
    field_simp
    ring
  rw [h, Real.exp_sub, Real.exp_log hpos]

/-- The setting of the paper: Polish state and action spaces. -/
example [TopologicalSpace S] [PolishSpace S] [BorelSpace S] [TopologicalSpace A] [PolishSpace A]
    [BorelSpace A] (M : RegMDP S A) : ∃ v : S → ℝ, IsBdd v ∧ ∀ s, M.optValue s = v s :=
  let ⟨v, hv, h, _⟩ := M.dpp
  ⟨v, hv, h⟩

end RegMDP

end FisherRaoMDP
