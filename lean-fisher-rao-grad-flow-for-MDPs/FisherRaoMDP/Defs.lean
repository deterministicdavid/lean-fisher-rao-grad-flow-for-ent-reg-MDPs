module

public import FisherRaoMDP.FixedPoint
public import FisherRaoMDP.Gibbs

/-!
# Entropy-regularised Markov decision processes

Definitions from Section 2.1 of the paper: the model `(S, A, P, c, γ)` with reference measure `μ`
and regularisation parameter `τ`, history-dependent stochastic policies, the law `ℙ^π_s` of the
state-action trajectory, the value function `V^π_τ`, the optimal value function `V^*_τ`, the
`Q`-function and the Bellman equation.

No topology is needed: `S` and `A` are measurable spaces. The paper's setting, Polish spaces with
their Borel σ-algebras, is a special case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Preorder
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

/-- An entropy-regularised MDP with bounded measurable cost. -/
structure RegMDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- transition kernel `P(ds' | s, a)` -/
  P : Kernel (S × A) S
  [markov : IsMarkovKernel P]
  /-- cost function -/
  c : S × A → ℝ
  c_bdd : IsBdd c
  /-- discount factor -/
  γ : ℝ
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1
  /-- reference measure -/
  μ : Measure A
  [prob : IsProbabilityMeasure μ]
  /-- regularisation parameter -/
  τ : ℝ
  τ_pos : 0 < τ

attribute [instance] RegMDP.markov RegMDP.prob

/-- A (possibly non-Markovian) stochastic policy `π = (π_n)`. The action at time `0` is drawn from
`init` given `s₀`, and the action at time `n + 1` from `step n` given the history
`((s₀, a₀), …, (s_n, a_n)), s_{n+1}`. -/
structure Policy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  init : Kernel S A
  step : ∀ n : ℕ, Kernel ((Iic n → S × A) × S) A
  [init_markov : IsMarkovKernel init]
  [step_markov : ∀ n, IsMarkovKernel (step n)]

attribute [instance] Policy.init_markov Policy.step_markov

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- The history `((s₀, a₀), …, (s_n, a_n))` of a trajectory. -/
abbrev hist (n : ℕ) (ω : ℕ → S × A) : Iic n → S × A := frestrictLe (π := fun _ ↦ S × A) n ω

namespace Policy

/-- The stationary Markov policy which uses the kernel `κ` at every time. -/
def stationary (κ : Kernel S A) [IsMarkovKernel κ] : Policy S A where
  init := κ
  step _ := κ.comap Prod.snd measurable_snd

/-- `π_n(· | h_n)` along the trajectory `ω`. -/
def actionLaw (π : Policy S A) : ℕ → (ℕ → S × A) → Measure A
  | 0, ω => π.init (ω 0).1
  | n + 1, ω => π.step n (hist n ω, (ω (n + 1)).1)

instance (π : Policy S A) (n : ℕ) (ω : ℕ → S × A) : IsProbabilityMeasure (π.actionLaw n ω) := by
  cases n <;> (unfold actionLaw; infer_instance)

@[simp] lemma actionLaw_stationary (κ : Kernel S A) [IsMarkovKernel κ] (n : ℕ) (ω : ℕ → S × A) :
    (stationary κ).actionLaw n ω = κ (ω n).1 := by
  cases n <;> simp [actionLaw, stationary, Kernel.comap_apply]

end Policy

namespace RegMDP

variable (M : RegMDP S A) (π : Policy S A)

/-- Law of `(s_{n+1}, a_{n+1})` given the history up to time `n`:
`P(ds' | s_n, a_n) π_{n+1}(da' | h_n, a_n, s')`. -/
def stepKernel (n : ℕ) : Kernel (Iic n → S × A) (S × A) :=
  (M.P.comap (fun h ↦ h ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) ⊗ₖ π.step n

instance (n : ℕ) : IsMarkovKernel (M.stepKernel π n) := by unfold stepKernel; infer_instance

/-- The law `ℙ^π_s` of the state-action trajectory started from `s`, given by the Ionescu–Tulcea
theorem. -/
def trajMeasure (s : S) : Measure (ℕ → S × A) :=
  Kernel.trajMeasure (X := fun _ ↦ S × A) (Measure.dirac s ⊗ₘ π.init) (M.stepKernel π)

instance (s : S) : IsProbabilityMeasure (M.trajMeasure π s) := by
  unfold trajMeasure; infer_instance

/-- `KL(π_n(· | h_n) | μ) ∈ [0, ∞]` along the trajectory `ω`. -/
def klCost (n : ℕ) (ω : ℕ → S × A) : ℝ≥0∞ := klDiv (π.actionLaw n ω) M.μ

/-- The regularised value function
`V^π_τ(s) = 𝔼^π_s [∑ γ^n (c(s_n, a_n) + τ KL(π_n(· | h_n) | μ))] ∈ ℝ ∪ {∞}`.
The cost part is a real number and the entropy part an element of `[0, ∞]`. -/
def value (s : S) : EReal :=
  ((∫ ω, ∑' n, M.γ ^ n * M.c (ω n) ∂M.trajMeasure π s : ℝ) : EReal)
  + ((∫⁻ ω, ∑' n, ENNReal.ofReal (M.γ ^ n * M.τ) * M.klCost π n ω ∂M.trajMeasure π s : ℝ≥0∞) :
      EReal)

/-- The optimal value function `V^*_τ(s) = inf_π V^π_τ(s)` over all policies. -/
def optValue (s : S) : EReal := ⨅ π : Policy S A, M.value π s

/-- `Q_v(s, a) = c(s, a) + γ ∫ v(s') P(ds' | s, a)`. -/
def Q (v : S → ℝ) (x : S × A) : ℝ := M.c x + M.γ * ∫ s', v s' ∂M.P x

/-- The Bellman equation
`v(s) = inf_{m ∈ 𝒫(A)} (∫ (c(s, a) + γ ∫ v(s') P(ds' | s, a)) m(da) + τ KL(m | μ))`. -/
def Bellman (v : S → ℝ) : Prop :=
  ∀ s, (v s : EReal) = ⨅ m : ProbabilityMeasure A, regObj M.τ M.μ (fun a ↦ M.Q v (s, a)) m

/-- The on-policy Bellman equation for the kernel `κ`:
`v(s) = ∫ (c(s, a) + τ ln (dκ/dμ)(a | s) + γ ∫ v(s') P(ds' | s, a)) κ(da | s)`. -/
def PolicyBellman (κ : Kernel S A) (v : S → ℝ) : Prop :=
  ∀ s, v s = ∫ a, (M.c (s, a) + M.τ * llr (κ s) M.μ a + M.γ * ∫ s', v s' ∂M.P (s, a)) ∂κ s

variable {M}

lemma isBdd_Q {v : S → ℝ} (hv : IsBdd v) : IsBdd (M.Q v) := by
  obtain ⟨hm, C, hC⟩ := hv
  obtain ⟨hcm, D, hD⟩ := M.c_bdd
  refine ⟨hcm.add ((hm.stronglyMeasurable.integral_kernel (κ := M.P)).measurable.const_mul _),
    D + M.γ * C, fun x ↦ ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hD x) ?_)
  rw [abs_mul, abs_of_nonneg M.γ_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd hC) M.γ_nonneg

end RegMDP

end FisherRaoMDP
