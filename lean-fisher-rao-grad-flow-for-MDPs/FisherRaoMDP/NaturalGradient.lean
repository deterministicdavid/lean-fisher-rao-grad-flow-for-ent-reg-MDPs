module

public import FisherRaoMDP.GlobalODE
public import FisherRaoMDP.OccupancyLipschitz
public import FisherRaoMDP.QuadraticMin
public import FisherRaoMDP.Stability

/-!
# The natural policy gradient flow for log-linear policies

Theorem 2.12 of the paper. Let `H` be a Hilbert space, `g : S × A → H` a bounded feature basis and
`π_θ = 𝛑(⟨θ, g⟩)` for `θ ∈ H`.

* `RegMDP.IsNPGFlow`: solutions of the clipped natural policy gradient flow (2.14), (2.15).
* `RegMDP.exists_unique_npgFlow`: well-posedness of the flow.
* `RegMDP.IsNPGFlow.isApproxFRFlow`: `π_{θ_t}` solves the approximate Fisher–Rao flow (2.11) with
  `Q_t = ⟨w_t, g⟩`.
* `RegMDP.npg_stability`: the bound (2.16).

The loss in (2.15) is a quadratic function of `w`. It is written with the bilinear form
`M.covB π ρ (u, v) = ∫ Cov_{π(· | s)}(u(s, ·), v(s, ·)) d^π_ρ(ds)` on `B_b(S × A)`, which is
Lipschitz in `π`, and the general result `mul_norm_sub_le_of_isMinOn` gives the regularity of the
minimiser.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Metric
open Real (exp log)
open scoped ENNReal Topology InnerProductSpace NNReal

noncomputable section

namespace FisherRaoMDP

/-! ### Feature bases -/

/-- A feature basis `g ∈ B_b(X; H)`. Strong measurability is the same as measurability if `H` is
separable. -/
structure Feature (X H : Type*) [MeasurableSpace X] [NormedAddCommGroup H] where
  /-- the function `X → H` -/
  toFun : X → H
  stronglyMeasurable : StronglyMeasurable toFun
  exists_norm_le : ∃ C, ∀ x, ‖toFun x‖ ≤ C

namespace Feature

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]

instance : CoeFun (Feature X H) fun _ ↦ X → H := ⟨toFun⟩

variable [InnerProductSpace ℝ H]

/-- The linear map `H → B_b(X)`, `θ ↦ ⟨θ, g(·)⟩`. -/
def pair (g : Feature X H) : H →L[ℝ] Bb X :=
  LinearMap.mkContinuousOfExistsBound
    { toFun θ := .mk (fun x ↦ ⟪θ, g x⟫_ℝ)
        ⟨(stronglyMeasurable_const.inner g.stronglyMeasurable).measurable, by
          obtain ⟨C, hC⟩ := g.exists_norm_le
          exact ⟨‖θ‖ * C, fun x ↦ (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))⟩⟩
      map_add' θ θ' := by ext x; exact inner_add_left _ _ _
      map_smul' r θ := by ext x; exact real_inner_smul_left _ _ _ } (by
    obtain ⟨C, hC⟩ := g.exists_norm_le
    refine ⟨|C|, fun θ ↦ Bb.norm_le (by positivity) fun x ↦ ?_⟩
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _))

@[simp] lemma pair_apply (g : Feature X H) (θ : H) (x : X) : g.pair θ x = ⟪θ, g x⟫_ℝ := rfl

/-- The centred features `g_π(s, a) = g(s, a) - ∫ g(s, a') π(da' | s)`. -/
def centred {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (g : Feature (S × A) H)
    (κ : Kernel S A) (x : S × A) : H := g x - ∫ a, g (x.1, a) ∂κ x.1

lemma inner_centred [CompleteSpace H] {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (g : Feature (S × A) H) (κ : Kernel S A) [IsMarkovKernel κ] (w : H) (x : S × A) :
    ⟪w, g.centred κ x⟫_ℝ = g.pair w x - ∫ a, g.pair w (x.1, a) ∂κ x.1 := by
  obtain ⟨C, hC⟩ := g.exists_norm_le
  have hi : Integrable (fun a ↦ g (x.1, a)) (κ x.1) :=
    .of_bound (g.stronglyMeasurable.comp_measurable measurable_prodMk_left).aestronglyMeasurable C
      (.of_forall fun a ↦ hC _)
  rw [centred, inner_sub_right, ← integral_inner hi]
  rfl

end Feature

namespace RegMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {M : RegMDP S A}

/-! ### Averages of functions with respect to a policy -/

/-- `s ↦ ∫ u(s, a) κ(da | s)` as an element of `B_b(S)`. -/
def meanB (κ : Kernel S A) [IsMarkovKernel κ] (u : Bb (S × A)) : Bb S :=
  .mk (fun s ↦ ∫ a, u (s, a) ∂κ s) (u.isBdd.integral_kernel κ)

lemma meanB_apply (κ : Kernel S A) [IsMarkovKernel κ] (u : Bb (S × A)) (s : S) :
    meanB κ u s = ∫ a, u (s, a) ∂κ s := rfl

lemma norm_meanB_le (κ : Kernel S A) [IsMarkovKernel κ] (u : Bb (S × A)) : ‖meanB κ u‖ ≤ ‖u‖ :=
  Bb.norm_le (norm_nonneg _) fun _ ↦ abs_integral_le_of_bdd fun _ ↦ u.abs_apply_le _

lemma norm_meanB_sub_le (Z Z' u u' : Bb (S × A)) :
    ‖meanB (M.policyB Z) u - meanB (M.policyB Z') u'‖
      ≤ ‖u - u'‖ + ‖u'‖ * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := by
  refine Bb.norm_le (by positivity) fun s ↦ ?_
  have e : (meanB (M.policyB Z) u - meanB (M.policyB Z') u') s = ∫ a, (u - u') (s, a) ∂M.policyB Z s
      + (∫ a, u' (s, a) ∂M.policyB Z s - ∫ a, u' (s, a) ∂M.policyB Z' s) := by
    simp only [Bb.sub_apply, meanB_apply]
    rw [integral_sub ((u.isBdd.section_right s).integrable _)
      ((u'.isBdd.section_right s).integrable _)]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_integral_le_of_bdd fun a ↦ (u - u').abs_apply_le _)
    (abs_integral_policyB_sub_le (u'.isBdd.section_right s) (fun a ↦ u'.abs_apply_le _) s))

/-- The product of two elements of `B_b(X)`. -/
def mulB {X : Type*} [MeasurableSpace X] (u v : Bb X) : Bb X := .mk _ (isBdd_mul u v)

lemma mulB_apply {X : Type*} [MeasurableSpace X] (u v : Bb X) (x : X) :
    mulB u v x = u x * v x := rfl

lemma norm_mulB_le {X : Type*} [MeasurableSpace X] (u v : Bb X) : ‖mulB u v‖ ≤ ‖u‖ * ‖v‖ :=
  Bb.norm_le (by positivity) fun x ↦ by
    rw [mulB_apply, abs_mul]
    exact mul_le_mul (u.abs_apply_le x) (v.abs_apply_le x) (abs_nonneg _) (norm_nonneg _)

/-! ### The averaged covariance -/

/-- `s ↦ Cov_{κ(· | s)}(u(s, ·), v(s, ·))`. -/
def covFun (κ : Kernel S A) [IsMarkovKernel κ] (u v : Bb (S × A)) : Bb S :=
  meanB κ (mulB u v) - mulB (meanB κ u) (meanB κ v)

lemma covFun_apply (κ : Kernel S A) [IsMarkovKernel κ] (u v : Bb (S × A)) (s : S) : covFun κ u v s
    = ∫ a, u (s, a) * v (s, a) ∂κ s - (∫ a, u (s, a) ∂κ s) * ∫ a, v (s, a) ∂κ s := rfl

lemma covFun_comm (κ : Kernel S A) [IsMarkovKernel κ] (u v : Bb (S × A)) :
    covFun κ u v = covFun κ v u := by
  ext s; simp only [covFun_apply, mul_comm]

lemma covFun_add_left (κ : Kernel S A) [IsMarkovKernel κ] (u u' v : Bb (S × A)) :
    covFun κ (u + u') v = covFun κ u v + covFun κ u' v := by
  ext s
  simp only [covFun_apply, Bb.add_apply, add_mul]
  rw [integral_add (((isBdd_mul u v).section_right s).integrable _)
    (((isBdd_mul u' v).section_right s).integrable _),
    integral_add ((u.isBdd.section_right s).integrable _) ((u'.isBdd.section_right s).integrable _)]
  ring

lemma covFun_smul_left (κ : Kernel S A) [IsMarkovKernel κ] (r : ℝ) (u v : Bb (S × A)) :
    covFun κ (r • u) v = r • covFun κ u v := by
  ext s
  simp only [covFun_apply, Bb.smul_apply, mul_assoc, integral_const_mul]
  ring

lemma norm_covFun_le (κ : Kernel S A) [IsMarkovKernel κ] (u v : Bb (S × A)) :
    ‖covFun κ u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have h1 := (norm_meanB_le κ (mulB u v)).trans (norm_mulB_le u v)
  have h2 := (norm_mulB_le (meanB κ u) (meanB κ v)).trans
    (mul_le_mul (norm_meanB_le κ u) (norm_meanB_le κ v) (norm_nonneg _) (norm_nonneg _))
  exact (norm_sub_le _ _).trans (by linarith)

/-- `Cov_{κ(· | s)}(u, u) = ∫ (u - ∫ u dκ)² dκ`. -/
lemma covFun_self (κ : Kernel S A) [IsMarkovKernel κ] (u : Bb (S × A)) (s : S) :
    covFun κ u u s = ∫ a, (u (s, a) - ∫ a', u (s, a') ∂κ s) ^ 2 ∂κ s := by
  have i1 := ((isBdd_mul u u).section_right s).integrable (κ s)
  have i2 := (u.isBdd.section_right s).integrable (κ s)
  set m := ∫ a, u (s, a) ∂κ s with hm
  have i3 : Integrable (fun a ↦ 2 * m * u (s, a) - m ^ 2) (κ s) :=
    (i2.const_mul _).sub (integrable_const _)
  have e : ∀ a, (u (s, a) - m) ^ 2 = u (s, a) * u (s, a) - (2 * m * u (s, a) - m ^ 2) :=
    fun a ↦ by ring
  simp_rw [e]
  rw [integral_sub i1 i3, integral_sub (i2.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, covFun_apply, ← hm]
  ring

lemma norm_covFun_sub_le (Z Z' u v : Bb (S × A)) :
    ‖covFun (M.policyB Z) u v - covFun (M.policyB Z') u v‖
      ≤ 3 * ‖u‖ * ‖v‖ * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := by
  set δ := ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ with hδ
  have h : ∀ w : Bb (S × A), ‖meanB (M.policyB Z) w - meanB (M.policyB Z') w‖ ≤ ‖w‖ * δ :=
    fun w ↦ by simpa using norm_meanB_sub_le (M := M) Z Z' w w
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have e : covFun (M.policyB Z) u v - covFun (M.policyB Z') u v
      = (meanB (M.policyB Z) (mulB u v) - meanB (M.policyB Z') (mulB u v))
        - (mulB (meanB (M.policyB Z) u - meanB (M.policyB Z') u) (meanB (M.policyB Z) v)
          + mulB (meanB (M.policyB Z') u) (meanB (M.policyB Z) v - meanB (M.policyB Z') v)) := by
    ext s; simp only [covFun, Bb.sub_apply, Bb.add_apply, mulB_apply]; ring
  have h1 : ‖meanB (M.policyB Z) (mulB u v) - meanB (M.policyB Z') (mulB u v)‖ ≤ ‖u‖ * ‖v‖ * δ :=
    (h _).trans (mul_le_mul_of_nonneg_right (norm_mulB_le u v) hδ0)
  have h2 := (norm_mulB_le (meanB (M.policyB Z) u - meanB (M.policyB Z') u)
    (meanB (M.policyB Z) v)).trans
    (mul_le_mul (h u) (norm_meanB_le _ v) (norm_nonneg _) (by positivity))
  have h3 := (norm_mulB_le (meanB (M.policyB Z') u)
    (meanB (M.policyB Z) v - meanB (M.policyB Z') v)).trans
    (mul_le_mul (norm_meanB_le _ u) (h v) (norm_nonneg _) (norm_nonneg _))
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h4 := norm_add_le (mulB (meanB (M.policyB Z) u - meanB (M.policyB Z') u)
    (meanB (M.policyB Z) v)) (mulB (meanB (M.policyB Z') u)
      (meanB (M.policyB Z) v - meanB (M.policyB Z') v))
  linarith

/-- The bilinear form `(u, v) ↦ ∫ Cov_{κ(· | s)}(u(s, ·), v(s, ·)) d^κ_ρ(ds)`. -/
def covB (M : RegMDP S A) (κ : Kernel S A) [IsMarkovKernel κ] (ρ : Measure S)
    [IsProbabilityMeasure ρ] : Bb (S × A) →L[ℝ] Bb (S × A) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v ↦ ∫ s, covFun κ u v s ∂M.occ κ ρ)
    (fun u u' v ↦ by
      rw [covFun_add_left]
      exact integral_add ((covFun κ u v).isBdd.integrable _) ((covFun κ u' v).isBdd.integrable _))
    (fun r u v ↦ by rw [covFun_smul_left]; exact integral_const_mul _ _)
    (fun u v v' ↦ by
      rw [covFun_comm κ u, covFun_add_left, covFun_comm κ u v, covFun_comm κ u v']
      exact integral_add ((covFun κ v u).isBdd.integrable _) ((covFun κ v' u).isBdd.integrable _))
    (fun r u v ↦ by
      rw [covFun_comm κ u, covFun_smul_left, covFun_comm κ u v]; exact integral_const_mul _ _)) 2
    fun u v ↦ (abs_integral_le_of_bdd fun s ↦ (covFun κ u v).abs_apply_le s).trans
      (norm_covFun_le κ u v)

lemma covB_apply (κ : Kernel S A) [IsMarkovKernel κ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (u v : Bb (S × A)) : M.covB κ ρ u v = ∫ s, covFun κ u v s ∂M.occ κ ρ := rfl

lemma isPosSemidefForm_covB (κ : Kernel S A) [IsMarkovKernel κ] (ρ : Measure S)
    [IsProbabilityMeasure ρ] : IsPosSemidefForm (M.covB κ ρ) where
  symm u v := by rw [covB_apply, covB_apply, covFun_comm]
  nonneg u := integral_nonneg fun s ↦ by
    rw [covFun_self]; exact integral_nonneg fun a ↦ sq_nonneg _

lemma norm_covB_le (κ : Kernel S A) [IsMarkovKernel κ] (ρ : Measure S) [IsProbabilityMeasure ρ] :
    ‖M.covB κ ρ‖ ≤ 2 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_two _

/-- The covariance form is Lipschitz in the policy. -/
lemma norm_covB_sub_le (Z Z' : Bb (S × A)) (ρ : Measure S) [IsProbabilityMeasure ρ] :
    ‖M.covB (M.policyB Z) ρ - M.covB (M.policyB Z') ρ‖
      ≤ 3 / (1 - M.γ) * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := by
  have hγ := M.one_sub_γ_pos
  have hγ0 := M.γ_nonneg
  set δ := ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖
  have hδ0 : 0 ≤ δ := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  have e : (M.covB (M.policyB Z) ρ - M.covB (M.policyB Z') ρ) u v
      = ∫ s, (covFun (M.policyB Z) u v - covFun (M.policyB Z') u v) s ∂M.occ (M.policyB Z) ρ
        + (∫ s, covFun (M.policyB Z') u v s ∂M.occ (M.policyB Z) ρ
          - ∫ s, covFun (M.policyB Z') u v s ∂M.occ (M.policyB Z') ρ) := by
    simp only [Bb.sub_apply]
    rw [integral_sub ((covFun (M.policyB Z) u v).isBdd.integrable _)
      ((covFun (M.policyB Z') u v).isBdd.integrable _), sub_add_sub_cancel]
    rfl
  rw [e]
  have h1 := (abs_integral_le_of_bdd (μ := M.occ (M.policyB Z) ρ)
    fun s ↦ (covFun (M.policyB Z) u v - covFun (M.policyB Z') u v).abs_apply_le s).trans
    (norm_covFun_sub_le Z Z' u v)
  have h2 := abs_integral_occ_sub_le (M := M) Z Z' ρ (covFun (M.policyB Z') u v).isBdd.1
    fun s ↦ ((covFun (M.policyB Z') u v).abs_apply_le s).trans (norm_covFun_le _ u v)
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : 3 * ‖u‖ * ‖v‖ * δ + M.γ / (1 - M.γ) * (2 * ‖u‖ * ‖v‖) * δ
      = 3 / (1 - M.γ) * δ * ‖u‖ * ‖v‖ - M.γ / (1 - M.γ) * (‖u‖ * ‖v‖ * δ) := by
    field_simp; ring
  rw [h3]
  have : 0 ≤ M.γ / (1 - M.γ) * (‖u‖ * ‖v‖ * δ) := by positivity
  linarith

/-! ### The natural policy gradient flow -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : Feature (S × A) H}
  {ρ : Measure S} {R lam : ℝ → ℝ} {θ w : ℝ → H}

/-- The log-linear policy `π_θ = 𝛑(⟨θ, g(·)⟩)`. -/
def logLinear (M : RegMDP S A) (g : Feature (S × A) H) (θ : H) : Kernel S A := M.policyB (g.pair θ)

instance (θ : H) : IsMarkovKernel (M.logLinear g θ) := by unfold logLinear; infer_instance

/-- The advantage function `A^κ_τ(s, a) = Q^κ_τ(s, a) - ∫ Q^κ_τ(s, a') κ(da' | s)`. -/
def adv (M : RegMDP S A) (κ : Kernel S A) [IsMarkovKernel κ] (x : S × A) : ℝ :=
  M.Q (M.V κ) x - ∫ a, M.Q (M.V κ) (x.1, a) ∂κ x.1

/-- The regularised loss in (2.15), as a function of `w ∈ H`:
`∫∫ |A^{π_θ}_τ(s, a) - ⟨w, g_{π_θ}(s, a)⟩|² π_θ(da | s) d^{π_θ}_ρ(ds) + λ ‖w‖²`. -/
def npgLoss (M : RegMDP S A) (ρ : Measure S) (g : Feature (S × A) H) (lam : ℝ) (θ w : H) : ℝ :=
  ∫ s, ∫ a, |M.adv (M.logLinear g θ) (s, a) - ⟪w, g.centred (M.logLinear g θ) (s, a)⟫_ℝ| ^ 2
    ∂M.logLinear g θ s ∂M.occ (M.logLinear g θ) ρ + lam * ‖w‖ ^ 2

/-- `θ` solves the natural policy gradient flow (2.14) on `[0, ∞)`, where `w_t` minimises the
regularised loss (2.15) over the ball of radius `R_t`:
`∂_t θ_t = -(w_t + τ θ_t)`. The derivative at `t = 0` is one-sided. -/
structure IsNPGFlow (M : RegMDP S A) (ρ : Measure S) (g : Feature (S × A) H) (R lam : ℝ → ℝ)
    (θ w : ℝ → H) : Prop where
  norm_le : ∀ t ∈ Ici (0 : ℝ), ‖w t‖ ≤ R t
  loss_le : ∀ t ∈ Ici (0 : ℝ), ∀ v, ‖v‖ ≤ R t →
    M.npgLoss ρ g (lam t) (θ t) (w t) ≤ M.npgLoss ρ g (lam t) (θ t) v
  hasDerivWithinAt : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt θ (-(w t + M.τ • θ t)) (Ici 0) t

/-- `A^{π_θ}_τ - ⟨w, g_{π_θ}⟩` is the centred version of `Q^{π_θ}_τ - ⟨w, g⟩`. -/
lemma adv_sub_inner [CompleteSpace H] (θ w : H) (x : S × A) :
    M.adv (M.logLinear g θ) x - ⟪w, g.centred (M.logLinear g θ) x⟫_ℝ
      = (M.QB (M.valueB (g.pair θ)) - g.pair w) x
        - ∫ a, (M.QB (M.valueB (g.pair θ)) - g.pair w) (x.1, a) ∂M.logLinear g θ x.1 := by
  have i := fun u : Bb (S × A) ↦ (u.isBdd.section_right x.1).integrable (M.logLinear g θ x.1)
  simp only [Bb.sub_apply]
  rw [g.inner_centred, integral_sub (i _) (i _), adv, sub_sub_sub_comm]
  rfl

/-- The loss (2.15) is a quadratic function of the type studied in `QuadraticMin.lean`. -/
lemma npgLoss_eq [CompleteSpace H] [IsProbabilityMeasure ρ] (l : ℝ) (θ w : H) :
    M.npgLoss ρ g l θ w = quadLoss (M.covB (M.logLinear g θ) ρ) g.pair
      (M.QB (M.valueB (g.pair θ))) l w := by
  rw [npgLoss, quadLoss, covB_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [adv_sub_inner, sq_abs]
  exact (covFun_self _ _ s).symm

lemma continuous_kerDens : Continuous fun Z ↦ M.kerDens (M.policyB Z) :=
  continuous_iff_continuousAt.2 fun Z ↦ (hasFDerivAt_kerDens Z).continuousAt

lemma continuous_QB_valueB : Continuous fun Z ↦ M.QB (M.valueB Z) := by
  have h1 : LipschitzWith ⟨M.γ, M.γ_nonneg⟩ M.QB := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact Bb.norm_le (mul_nonneg M.γ_nonneg (norm_nonneg _)) fun x ↦
      abs_Q_sub_le u.isBdd v.isBdd (fun s ↦ (u - v).abs_apply_le s) x
  exact h1.continuous.comp
    (continuous_iff_continuousAt.2 fun Z ↦ (M.hasFDerivAt_valueB Z).continuousAt)

lemma continuous_covB (ρ : Measure S) [IsProbabilityMeasure ρ] :
    Continuous fun Z ↦ M.covB (M.policyB Z) ρ := by
  refine continuous_iff_continuousAt.2 fun Z ↦
    (tendsto_iff_norm_sub_tendsto_zero (E := Bb (S × A) →L[ℝ] Bb (S × A) →L[ℝ] ℝ)).2 ?_
  have h := (tendsto_iff_norm_sub_tendsto_zero.1
    ((continuous_kerDens (M := M)).tendsto Z)).const_mul (3 / (1 - M.γ))
  rw [mul_zero] at h
  exact squeeze_zero (fun Z' ↦ norm_nonneg (M.covB (M.policyB Z') ρ - M.covB (M.policyB Z) ρ))
    (fun Z' ↦ norm_covB_sub_le Z' Z ρ) h

section WellPosed

variable [CompleteSpace H] [IsProbabilityMeasure ρ]

/-- Along a solution, `w` is continuous. -/
lemma IsNPGFlow.continuousOn_w (h : M.IsNPGFlow ρ g R lam θ w) (hRc : ContinuousOn R (Ici 0))
    (hlc : ContinuousOn lam (Ici 0)) (hR : ∀ t ∈ Ici 0, 0 < R t) (hlam : ∀ t ∈ Ici 0, 0 < lam t) :
    ContinuousOn w (Ici 0) := by
  have hθ : ContinuousOn (fun t ↦ g.pair (θ t)) (Ici 0) :=
    g.pair.continuous.comp_continuousOn fun t ht ↦ (h.hasDerivWithinAt t ht).continuousWithinAt
  refine continuousOn_of_isMinOn (Φ := g.pair) (b := fun t ↦ M.covB (M.logLinear g (θ t)) ρ)
    (q := fun t ↦ M.QB (M.valueB (g.pair (θ t)))) ((continuous_covB ρ).comp_continuousOn hθ)
    (continuous_QB_valueB.comp_continuousOn hθ) hlc hRc (fun t _ ↦ isPosSemidefForm_covB _ ρ)
    hlam hR (fun t ht ↦ mem_closedBall_zero_iff.2 (h.norm_le t ht)) fun t ht v hv ↦ ?_
  have := h.loss_le t ht v (mem_closedBall_zero_iff.1 hv)
  rwa [npgLoss_eq, npgLoss_eq] at this

omit [CompleteSpace H] in
/-- The minimiser in (2.15) is locally Lipschitz in `θ`, uniformly for `t` in bounded intervals. -/
lemma exists_lipschitz_npgMin {T L : ℝ} {f : ℝ → H → H} (hRc : ContinuousOn R (Ici 0))
    (hlc : ContinuousOn lam (Ici 0)) (hR : ∀ t ∈ Ici 0, 0 < R t) (hlam : ∀ t ∈ Ici 0, 0 < lam t)
    (hf : ∀ t ∈ Ici (0 : ℝ), ∀ θ, f t θ ∈ closedBall 0 (R t) ∧
      IsMinOn (quadLoss (M.covB (M.logLinear g θ) ρ) g.pair (M.QB (M.valueB (g.pair θ))) (lam t))
        (closedBall 0 (R t)) (f t θ)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (f t) (closedBall 0 L) := by
  have hγ := M.one_sub_γ_pos
  have hγ0 := M.γ_nonneg
  have hτ := M.τ_pos
  have hsub : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hRc.mono hsub).div (hlc.mono hsub) fun t ht ↦ (hlam t (hsub ht)).ne')
  obtain ⟨D₂, hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hlc.mono hsub).inv₀ fun t ht ↦ (hlam t (hsub ht)).ne')
  set G := ‖g.pair‖
  have hG : 0 ≤ G := norm_nonneg _
  set N := G * |L|
  have hN : 0 ≤ N := by positivity
  -- Lipschitz constants of `θ ↦ covB π_θ ρ` and `θ ↦ Q^{π_θ}`, and a bound for the latter
  set K₁ := 3 / (1 - M.γ) * (2 * G)
  set K₂ := 2 * M.γ / (1 - M.γ) ^ 2 * (‖M.cB‖ + 2 * M.τ * (N + N)) * G
  set P := ‖M.cB‖ + M.γ * (1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * N))
  refine ⟨Real.toNNReal (D₁ * (K₁ * G ^ 2) + D₂ * ((K₁ * P + 2 * K₂) * G)), fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hb : ∀ {z : H}, z ∈ closedBall (0 : H) L → ‖g.pair z‖ ≤ N := fun {z} hz ↦
    (g.pair.le_opNorm z).trans (mul_le_mul_of_nonneg_left
      ((mem_closedBall_zero_iff.1 hz).trans (le_abs_self L)) hG)
  have hd : ‖g.pair x - g.pair y‖ ≤ G * ‖x - y‖ := by rw [← map_sub]; exact g.pair.le_opNorm _
  set bx := M.covB (M.logLinear g x) ρ
  set by' := M.covB (M.logLinear g y) ρ
  set qx := M.QB (M.valueB (g.pair x))
  set qy := M.QB (M.valueB (g.pair y))
  have h1 : ‖bx - by'‖ ≤ K₁ * ‖x - y‖ := by
    refine (norm_covB_sub_le (g.pair x) (g.pair y) ρ).trans ?_
    calc _ ≤ 3 / (1 - M.γ) * (2 * (G * ‖x - y‖)) := by
          gcongr; exact (norm_kerDens_sub_le _ _).trans (by gcongr)
      _ = _ := by simp only [K₁]; ring
  have h2 : ‖qx - qy‖ ≤ K₂ * ‖x - y‖ := by
    refine (norm_QB_sub_le (g.pair x) (g.pair y)).trans ?_
    calc _ ≤ 2 * M.γ / (1 - M.γ) ^ 2 * (‖M.cB‖ + 2 * M.τ * (N + N)) * (G * ‖x - y‖) := by
          gcongr
          · exact hb hx
          · exact hb hy
      _ = _ := by simp only [K₂]; ring
  have h3 : ‖qx‖ ≤ P := by
    refine Bb.norm_le (by positivity) fun z ↦ (abs_Q_le (M.valueB (g.pair x)) z).trans ?_
    simp only [P]
    gcongr
    refine (norm_valueB_le (g.pair x)).trans ?_
    gcongr
    exact hb hx
  have h4 : ‖by' qy - bx qx‖ ≤ (K₁ * P + 2 * K₂) * ‖x - y‖ := by
    have e : by' qy - bx qx = -((bx - by') qx + by' (qx - qy)) := by
      rw [map_sub, _root_.sub_apply]; abel
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h5 := ((bx - by').le_opNorm qx).trans (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
    have h6 := (by'.le_opNorm (qx - qy)).trans
      (mul_le_mul (norm_covB_le _ ρ) h2 (norm_nonneg _) zero_le_two)
    linarith
  have ht0 := hsub ht
  have h5 : lam t * ‖f t x - f t y‖ ≤ R t * ‖bx - by'‖ * G ^ 2 + ‖by' qy - bx qx‖ * G :=
    mul_norm_sub_le_of_isMinOn' (isPosSemidefForm_covB _ ρ) (isPosSemidefForm_covB _ ρ) (hlam t ht0)
      (hR t ht0) (hf t ht0 x).1 (hf t ht0 x).2 (hf t ht0 y).1 (hf t ht0 y).2
  have hl := hlam t ht0
  have h6 : ‖f t x - f t y‖ ≤ R t / lam t * (‖bx - by'‖ * G ^ 2)
      + (lam t)⁻¹ * (‖by' qy - bx qx‖ * G) := by
    rw [← mul_le_mul_iff_right₀ hl]
    refine h5.trans_eq ?_
    field_simp
  have h7 := (le_abs_self _).trans (hD₁ t ht)
  have h8 := (le_abs_self _).trans (hD₂ t ht)
  have h9 : 0 ≤ R t / lam t := (div_pos (hR t ht0) hl).le
  rw [dist_eq_norm, dist_eq_norm]
  refine h6.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
    (norm_nonneg _)))
  calc _ ≤ D₁ * (K₁ * ‖x - y‖ * G ^ 2) + D₂ * ((K₁ * P + 2 * K₂) * ‖x - y‖ * G) := by
        refine add_le_add (mul_le_mul h7 (by gcongr) (by positivity) (h9.trans h7))
          (mul_le_mul h8 (by gcongr) (by positivity) ((inv_pos.2 hl).le.trans h8))
    _ = _ := by ring

/-- **Theorem 2.12**, well-posedness. Let `ρ ∈ 𝒫(S)` and let `R, λ : [0, ∞) → (0, ∞)` be continuous.
For every `θ₀ ∈ H`, the natural policy gradient flow (2.14), (2.15) has exactly one solution on
`[0, ∞)` with `θ 0 = θ₀`, and `θ` is continuously differentiable. -/
theorem exists_unique_npgFlow (ρ : Measure S) [IsProbabilityMeasure ρ] (g : Feature (S × A) H)
    (hRc : ContinuousOn R (Ici 0)) (hlc : ContinuousOn lam (Ici 0)) (hR : ∀ t ∈ Ici 0, 0 < R t)
    (hlam : ∀ t ∈ Ici 0, 0 < lam t) (θ₀ : H) :
    ∃ θ w, (θ 0 = θ₀ ∧ M.IsNPGFlow ρ g R lam θ w ∧ ContDiffOn ℝ 1 θ (Ici 0)) ∧
      ∀ θ' w', θ' 0 = θ₀ → M.IsNPGFlow ρ g R lam θ' w' →
        EqOn θ' θ (Ici 0) ∧ EqOn w' w (Ici 0) := by
  -- `f t θ` is the minimiser in (2.15)
  choose! f hf using fun t (ht : t ∈ Ici (0 : ℝ)) (θ : H) ↦
    exists_isMinOn_quadLoss (isPosSemidefForm_covB (M := M) (M.logLinear g θ) ρ) (hlam t ht)
      (hR t ht).le g.pair (M.QB (M.valueB (g.pair θ)))
  have hL : ∀ T L : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (f t) (closedBall 0 L) :=
    fun T L ↦ exists_lipschitz_npgMin hRc hlc hR hlam hf
  obtain ⟨θ, h0, hθ⟩ := exists_solution_damped (τ := M.τ) hRc
    (fun t ht x ↦ mem_closedBall_zero_iff.1 (hf t ht x).1)
    (fun x ↦ continuousOn_of_isMinOn (Φ := g.pair) continuousOn_const continuousOn_const hlc hRc
      (fun _ _ ↦ isPosSemidefForm_covB (M.logLinear g x) ρ) hlam hR (fun t ht ↦ (hf t ht x).1)
      fun t ht ↦ (hf t ht x).2) hL θ₀
  have hsol : M.IsNPGFlow ρ g R lam θ fun t ↦ f t (θ t) :=
    ⟨fun t ht ↦ mem_closedBall_zero_iff.1 (hf t ht _).1, fun t ht v hv ↦ by
      rw [npgLoss_eq, npgLoss_eq]; exact (hf t ht _).2 (mem_closedBall_zero_iff.2 hv), hθ⟩
  refine ⟨θ, fun t ↦ f t (θ t), ⟨h0, hsol, ?_⟩, fun θ' w' h0' h' ↦ ?_⟩
  · have hc : ContinuousOn θ (Ici 0) := fun t ht ↦ (hθ t ht).continuousWithinAt
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).2
      ⟨fun t ht ↦ (hθ t ht).differentiableWithinAt, ?_⟩
    exact ((hsol.continuousOn_w hRc hlc hR hlam).add (hc.const_smul M.τ)).neg.congr fun t ht ↦
      (hθ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  · have hw : ∀ t ∈ Ici 0, w' t = f t (θ' t) := fun t ht ↦
      eq_of_isMinOn (isPosSemidefForm_covB (M := M) (M.logLinear g (θ' t)) ρ) (hlam t ht) (hR t ht)
        (mem_closedBall_zero_iff.2 (h'.norm_le t ht)) (fun v hv ↦ by
          have := h'.loss_le t ht v (mem_closedBall_zero_iff.1 hv)
          rwa [npgLoss_eq, npgLoss_eq] at this) (hf t ht _).1 (hf t ht _).2
    have he : EqOn θ' θ (Ici 0) := fun t ht ↦
      eqOn_of_damped (hL t) (h0'.trans h0.symm)
        (fun r hr ↦ hw r hr.1 ▸ (h'.hasDerivWithinAt r hr.1).mono Icc_subset_Ici_self)
        (fun r hr ↦ (hθ r hr.1).mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩
    exact ⟨he, fun t ht ↦ by simp only [hw t ht, he ht]⟩

end WellPosed

/-! ### The policies solve an approximate Fisher–Rao flow -/

/-- The field of the approximate Fisher–Rao flow is the derivative of `𝛑` in the direction
`-(q + τ Z)`. -/
lemma approxField_eq_dkerDens (q Z : Bb (S × A)) :
    M.approxField q (M.policyB Z) = M.dkerDens Z (-(q + M.τ • Z)) := by
  rw [← policyB_normalise Z, approxField_policyB (normalised_normalise Z), dkerDens_apply]
  congr 1
  ext x
  have i : Integrable (fun a ↦ q (x.1, a) + M.τ * Z (x.1, a)) (M.policyB Z x.1) :=
    ((q.isBdd.add (Z.isBdd.const_mul M.τ)).section_right x.1).integrable _
  have e : ∀ a, q (x.1, a) + M.τ * M.normalise Z (x.1, a)
      = q (x.1, a) + M.τ * Z (x.1, a) - M.τ * log (∫ a, exp (Z (x.1, a)) ∂M.μ) := fun a ↦ by
    change _ + M.τ * (Z (x.1, a) - log _) = _; ring
  simp only [centred, Bb.neg_apply, Bb.add_apply, Bb.smul_apply, policyB_normalise, e]
  rw [(normalised_normalise Z).dens_eq, exp_normalise, integral_sub i (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_neg]
  ring

/-- If `θ` solves the natural policy gradient flow, then `π_{θ_t}` solves the approximate Fisher–Rao
flow (2.11) with `Q_t = ⟨w_t, g(·)⟩`. -/
theorem IsNPGFlow.isApproxFRFlow (h : M.IsNPGFlow ρ g R lam θ w) :
    M.IsApproxFRFlow (Ici 0) (fun t ↦ g.pair (w t)) fun t ↦ M.logLinear g (θ t) := by
  have hd : ∀ t ∈ Ici 0, HasDerivWithinAt (fun r ↦ M.kerDens (M.logLinear g (θ r)))
      (M.approxField (g.pair (w t)) (M.logLinear g (θ t))) (Ici 0) t := fun t ht ↦ by
    have h1 := (hasFDerivAt_kerDens (M := M) (g.pair (θ t))).comp_hasDerivWithinAt t
      (g.pair.hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt t ht))
    rwa [map_neg, map_add, map_smul, ← approxField_eq_dkerDens] at h1
  exact ⟨fun t _ ↦ M.memPiMu_policyB _, fun t ht ↦ (hd t ht).continuousWithinAt,
    fun t ht _ ↦ hd t ht⟩

/-! ### Continuity of the approximation error -/

lemma continuous_meanB :
    Continuous fun p : Bb (S × A) × Bb (S × A) ↦ meanB (M.policyB p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hc : Continuous fun p : Bb (S × A) × Bb (S × A) ↦
      ‖p.2 - p₀.2‖ + ‖p₀.2‖ * ‖M.kerDens (M.policyB p.1) - M.kerDens (M.policyB p₀.1)‖ :=
    (continuous_snd.sub continuous_const).norm.add
      (continuous_const.mul ((continuous_kerDens.comp continuous_fst).sub continuous_const).norm)
  have h := hc.tendsto p₀
  simp only [sub_self, norm_zero, mul_zero, add_zero] at h
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ norm_meanB_sub_le p.1 p₀.1 p.2 p₀.2) h

/-- `|u - ∫ u dκ|` as an element of `B_b(S × A)`. -/
def absCentredB (κ : Kernel S A) [IsMarkovKernel κ] (u : Bb (S × A)) : Bb (S × A) :=
  .mk (fun x ↦ |u x - ∫ a, u (x.1, a) ∂κ x.1|) (by
    have h := u.isBdd.sub ((u.isBdd.integral_kernel κ).comp measurable_fst)
    exact ⟨h.1.abs, h.2.imp fun _ h x ↦ (abs_abs _).trans_le (h x)⟩)

lemma continuous_absCentredB :
    Continuous fun p : Bb (S × A) × Bb (S × A) ↦ absCentredB (M.policyB p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hc : Continuous fun p : Bb (S × A) × Bb (S × A) ↦
      ‖p.2 - p₀.2‖ + ‖meanB (M.policyB p.1) p.2 - meanB (M.policyB p₀.1) p₀.2‖ :=
    (continuous_snd.sub continuous_const).norm.add (continuous_meanB.sub continuous_const).norm
  have h := hc.tendsto p₀
  simp only [sub_self, norm_zero, add_zero] at h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ Bb.norm_le (by positivity) fun x ↦ ?_) h
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have h1 := (p.2 - p₀.2).abs_apply_le x
  have h2 := (meanB (M.policyB p.1) p.2 - meanB (M.policyB p₀.1) p₀.2).abs_apply_le x.1
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma continuous_l1Err (ν : Measure S) [IsProbabilityMeasure ν] (πref : Kernel S A)
    [IsMarkovKernel πref] : Continuous fun p : Bb (S × A) × Bb (S × A) ↦
      l1Err ν (M.policyB p.1) πref fun x ↦ p.2 x - ∫ a, p.2 (x.1, a) ∂M.policyB p.1 x.1 := by
  have hI : Continuous fun v : Bb S ↦ ∫ s, v s ∂ν := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      ← integral_sub (u.isBdd.integrable _) (v.isBdd.integrable _)]
    exact abs_integral_le_of_bdd fun s ↦ (u - v).abs_apply_le s
  have hM : Continuous fun u : Bb (S × A) ↦ meanB πref u := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine Bb.norm_le (norm_nonneg _) fun s ↦ ?_
    simp only [Bb.sub_apply, meanB_apply]
    rw [← integral_sub ((u.isBdd.section_right s).integrable _)
      ((v.isBdd.section_right s).integrable _)]
    exact abs_integral_le_of_bdd fun a ↦ (u - v).abs_apply_le _
  have h1 := hI.comp ((continuous_meanB (M := M)).comp
    (continuous_fst.prodMk (continuous_absCentredB (M := M))))
  have h2 := hI.comp (hM.comp (continuous_absCentredB (M := M)))
  refine ((h1.add h2).const_mul 2⁻¹).congr fun p ↦ ?_
  have h3 := l1Err_eq ν (M.policyB p.1) πref (φ := fun x ↦ p.2 x
    - ∫ a, p.2 (x.1, a) ∂M.policyB p.1 x.1)
    (p.2.isBdd.sub ((p.2.isBdd.integral_kernel (M.policyB p.1)).comp measurable_fst))
  rw [inv_mul_eq_div, div_eq_iff two_ne_zero, mul_comm _ (2 : ℝ), h3]
  rfl

/-! ### The performance bound -/

/-- **Theorem 2.12**, the bound (2.16). Let `ρ ∈ 𝒫(S)`, let `R, λ : [0, ∞) → (0, ∞)` be continuous,
and let `θ` solve the natural policy gradient flow (2.14), (2.15). Let
`π^*_τ(da | s) = exp (-(Q^*_τ(s, a) - V^*_τ(s)) / τ) μ(da)`, let `π_ref ∈ 𝒫(A | S)` be such that
`μ ≪ π_ref(· | s)` for all `s`, assume that `d^{π^*_τ}_ρ ≪ ρ`, and let `C ∈ ℝ` be an upper bound for
the concentrability coefficient
`‖dd^{π^*_τ}_ρ / dρ‖_{L^∞(ρ)} + ‖d(d^{π^*_τ}_ρ ⊗ π^*_τ) / d(ρ ⊗ π_ref)‖_{L^∞(ρ ⊗ π_ref)}`.
Then for all `t > 0`, the minimum of `r ↦ V^{π_{θ_r}}_τ(ρ)` on `[0, t]` is attained, and
`min_{r ∈ [0, t]} V^{π_{θ_r}}_τ(ρ) - V^*_τ(ρ)
  ≤ τ / ((1 - γ) (e^{τt} - 1)) (∫ KL(π^*_τ | π_{θ_0}) dd^{π^*_τ}_ρ
  + 2 C ∫_0^t e^{τr} ‖A^{π_{θ_r}}_τ - ⟨w_r, g_{π_{θ_r}}⟩‖_{L¹(ρ ⊗ (π_{θ_r} + π_ref) / 2)} dr)`. -/
theorem npg_stability [CompleteSpace H] [IsProbabilityMeasure ρ]
    [MeasurableSpace.CountablyGenerated A] (h : M.IsNPGFlow ρ g R lam θ w)
    (hRc : ContinuousOn R (Ici 0)) (hlc : ContinuousOn lam (Ici 0)) (hR : ∀ t ∈ Ici 0, 0 < R t)
    (hlam : ∀ t ∈ Ici 0, 0 < lam t) {t : ℝ} (ht : 0 < t) {κs : Kernel S A} [IsMarkovKernel κs]
    (hs : ∀ s, κs s = M.μ.withDensity fun a ↦
      ENNReal.ofReal (exp (-(M.Q M.optV (s, a) - M.optV s) / M.τ)))
    {πref : Kernel S A} [IsMarkovKernel πref] (hρ : M.occ κs ρ ≪ ρ) (hπ : ∀ s, M.μ ≪ πref s)
    {C : ℝ} (hC : essSup ((M.occ κs ρ).rnDeriv ρ) ρ
      + essSup ((M.occ κs ρ ⊗ₘ κs).rnDeriv (ρ ⊗ₘ πref)) (ρ ⊗ₘ πref) ≤ ENNReal.ofReal C) :
    ∃ r ∈ Icc 0 t, (∀ r' ∈ Icc 0 t,
        ∫ s, M.V (M.logLinear g (θ r)) s ∂ρ ≤ ∫ s, M.V (M.logLinear g (θ r')) s ∂ρ) ∧
      ∫ s, M.V (M.logLinear g (θ r)) s ∂ρ - ∫ s, M.optV s ∂ρ
        ≤ M.τ / ((1 - M.γ) * (exp (M.τ * t) - 1))
          * (∫ s, (klDiv (κs s) (M.logLinear g (θ 0) s)).toReal ∂M.occ κs ρ
            + 2 * C * ∫ r in 0..t, exp (M.τ * r) * l1Err ρ (M.logLinear g (θ r)) πref
                fun x ↦ M.adv (M.logLinear g (θ r)) x
                  - ⟪w r, g.centred (M.logLinear g (θ r)) x⟫_ℝ) := by
  have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hRc.mono hsub)
  -- the function `F_r(s) = -∫ (Q^{π_r}_τ - ⟨w_r, g⟩) dπ_r` turns `Q^{π_r}_τ - ⟨w_r, g⟩` into
  -- `A^{π_r}_τ - ⟨w_r, g_{π_r}⟩`
  let ψ : ℝ → Bb (S × A) := fun r ↦ M.QB (M.valueB (g.pair (θ r))) - g.pair (w r)
  let F : ℝ → Bb S := fun r ↦ -meanB (M.logLinear g (θ r)) (ψ r)
  have e : ∀ r, (fun x ↦ M.Q (M.V (M.logLinear g (θ r))) x - g.pair (w r) x + F r x.1)
      = fun x ↦ M.adv (M.logLinear g (θ r)) x - ⟪w r, g.centred (M.logLinear g (θ r)) x⟫_ℝ :=
    fun r ↦ by
      ext x
      rw [adv_sub_inner, sub_eq_add_neg _ (∫ a, _ ∂_)]
      rfl
  have hc : ContinuousOn (fun r ↦ exp (M.τ * r) * l1Err ρ (M.logLinear g (θ r)) πref
      fun x ↦ M.adv (M.logLinear g (θ r)) x - ⟪w r, g.centred (M.logLinear g (θ r)) x⟫_ℝ)
      (Ici 0) := by
    have hθ : ContinuousOn (fun r ↦ g.pair (θ r)) (Ici 0) :=
      g.pair.continuous.comp_continuousOn fun t ht ↦ (h.hasDerivWithinAt t ht).continuousWithinAt
    have hψ : ContinuousOn ψ (Ici 0) := (continuous_QB_valueB.comp_continuousOn hθ).sub
      (g.pair.continuous.comp_continuousOn (h.continuousOn_w hRc hlc hR hlam))
    refine ContinuousOn.mul (by fun_prop)
      (((continuous_l1Err (M := M) ρ πref).comp_continuousOn (hθ.prodMk hψ)).congr fun r _ ↦ ?_)
    simp only [adv_sub_inner]
    rfl
  have := stability (B := ‖g.pair‖ * B) h.isApproxFRFlow ht (fun r hr ↦ (g.pair.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((h.norm_le r hr.1).trans ((le_abs_self _).trans (hB r hr)))
        (norm_nonneg _))) hs hρ hπ hC F (by
      simp only [e]
      exact (hc.mono (by rw [uIcc_of_le ht.le]; exact hsub)).intervalIntegrable)
  simpa only [e] using this

end RegMDP

end FisherRaoMDP
