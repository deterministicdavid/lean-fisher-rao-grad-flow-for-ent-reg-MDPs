module

public import FisherRaoMDP.Main
public import FisherRaoMDP.Occupancy

/-!
# The performance difference lemma

* `RegMDP.MemPiMu`: the policy class `Π_μ` of Definition 2.2.
* `RegMDP.V`, `RegMDP.optV`: the real-valued functions `V^π_τ` (for `π ∈ Π_μ`) and `V^*_τ`.
* `RegMDP.flatDeriv`: the flat derivative `δV^π_τ/δπ = Q^π_τ + τ ln (dπ/dμ) - V^π_τ`.
* `RegMDP.performance_difference`: Lemma 2.3 of the paper.
* `RegMDP.V_sub_le_gap`: Lemma 4.11 of the paper (L-smoothness).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-! ### Closure properties of `B_b` -/

namespace IsBdd

variable {u v : S → ℝ}

lemma add (hu : IsBdd u) (hv : IsBdd v) : IsBdd fun s ↦ u s + v s := by
  obtain ⟨hum, C, hC⟩ := hu
  obtain ⟨hvm, D, hD⟩ := hv
  exact ⟨hum.add hvm, C + D, fun s ↦ (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩

lemma const_mul (hu : IsBdd u) (r : ℝ) : IsBdd fun s ↦ r * u s := by
  obtain ⟨hum, C, hC⟩ := hu
  exact ⟨hum.const_mul r, |r| * C, fun s ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg r)⟩

lemma sub (hu : IsBdd u) (hv : IsBdd v) : IsBdd fun s ↦ u s - v s := by
  simpa [sub_eq_add_neg] using hu.add (hv.const_mul (-1))

lemma comp {T : Type*} [MeasurableSpace T] (hu : IsBdd u) {g : T → S} (hg : Measurable g) :
    IsBdd fun t ↦ u (g t) :=
  ⟨hu.1.comp hg, hu.2.imp fun _ h t ↦ h (g t)⟩

lemma integrable (hu : IsBdd u) (ν : Measure S) [IsFiniteMeasure ν] : Integrable u ν :=
  let ⟨_, hC⟩ := hu.2
  integrable_of_bdd hu.1 hC

lemma section_right {f : S × A → ℝ} (hf : IsBdd f) (s : S) : IsBdd fun a ↦ f (s, a) :=
  hf.comp (by fun_prop : Measurable fun a ↦ (s, a))

lemma integral_kernel {f : S × A → ℝ} (hf : IsBdd f) (κ : Kernel S A) [IsMarkovKernel κ] :
    IsBdd fun s ↦ ∫ a, f (s, a) ∂κ s :=
  let ⟨C, hC⟩ := hf.2
  ⟨(hf.1.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable, C,
    fun _ ↦ abs_integral_le_of_bdd fun _ ↦ hC _⟩

lemma log_integral_exp {f : S × A → ℝ} (hf : IsBdd f) (μ : Measure A) [IsProbabilityMeasure μ] :
    IsBdd fun s ↦ log (∫ a, exp (f (s, a)) ∂μ) := by
  obtain ⟨hm, C, hC⟩ := hf
  have h : Measurable fun s ↦ ∫ a, exp (f (s, a)) ∂μ :=
    (StronglyMeasurable.integral_prod_right' (f := fun x : S × A ↦ exp (f x))
      (by fun_prop : Measurable _).stronglyMeasurable).measurable
  exact ⟨h.log, C, fun s ↦ abs_log_integral_exp_le (by fun_prop) fun a ↦ hC _⟩

end IsBdd

namespace RegMDP

variable (M : RegMDP S A)

/-! ### The class `Π_μ` and the value functions -/

/-- `κ = 𝛑(f)` with `f ∈ B_b(S × A)`, that is, `κ(da | s) ∝ exp (f(s, a)) μ(da)`. -/
def IsGibbs (κ : Kernel S A) (f : S × A → ℝ) : Prop :=
  IsBdd f ∧ ∀ s, κ s = M.μ.tilted fun a ↦ f (s, a)

/-- `κ ∈ Π_μ` (Definition 2.2). -/
def MemPiMu (κ : Kernel S A) : Prop := ∃ f, M.IsGibbs κ f

/-- `V^π_τ` as a real-valued function. For `π ∈ Π_μ` nothing is lost by taking real parts, see
`RegMDP.coe_V`. -/
def V (κ : Kernel S A) [IsMarkovKernel κ] (s : S) : ℝ := (M.value (.stationary κ) s).toReal

/-- `V^*_τ` as a real-valued function, see `RegMDP.coe_optV`. -/
def optV (s : S) : ℝ := (M.optValue s).toReal

/-- The flat derivative `δV^π_τ/δπ = Q^π_τ + τ ln (dπ/dμ) - V^π_τ`. -/
def flatDeriv (κ : Kernel S A) [IsMarkovKernel κ] (x : S × A) : ℝ :=
  M.Q (M.V κ) x + M.τ * llr (κ x.1) M.μ x.2 - M.V κ x.1

/-- `∫ δV^{π'}_τ/δπ (s, a) π(da | s) + L KL(π(· | s) | π'(· | s))` for `π = κ` and `π' = κ'`. -/
def gap (L : ℝ) (κ κ' : Kernel S A) [IsMarkovKernel κ'] (s : S) : ℝ :=
  ∫ a, M.flatDeriv κ' (s, a) ∂κ s + L * (klDiv (κ s) (κ' s)).toReal

variable {M} {κ κ' : Kernel S A} {f : S × A → ℝ}

lemma IsGibbs.memPiMu (h : M.IsGibbs κ f) : M.MemPiMu κ := ⟨f, h⟩

lemma IsGibbs.absolutelyContinuous (h : M.IsGibbs κ f) (s : S) : κ s ≪ M.μ :=
  h.2 s ▸ tilted_absolutelyContinuous _ _

lemma IsGibbs.absolutelyContinuous' (h : M.IsGibbs κ f) (s : S) : M.μ ≪ κ s := by
  obtain ⟨C, hC⟩ := h.1.2
  exact h.2 s ▸ absolutelyContinuous_tilted
    (integrable_exp_of_bdd (h.1.section_right s).1 fun a ↦ hC _)

variable [IsMarkovKernel κ] [IsMarkovKernel κ']

lemma exists_V (hκ : M.MemPiMu κ) : IsBdd (M.V κ) ∧
    (∀ s, (M.V κ s : EReal) = M.value (.stationary κ) s) ∧ M.PolicyBellman κ (M.V κ) := by
  obtain ⟨f, hf, hκ⟩ := hκ
  obtain ⟨v, hv, hval, huniq⟩ := M.on_policy κ hf hκ
  have h : M.V κ = v := funext fun s ↦ by rw [V, hval, EReal.toReal_coe]
  exact ⟨h ▸ hv, fun s ↦ by rw [h, hval], h ▸ (huniq v hv).2 rfl⟩

lemma isBdd_V (hκ : M.MemPiMu κ) : IsBdd (M.V κ) := (exists_V hκ).1

/-- For `π ∈ Π_μ` the value function is finite, so that `V` is `V^π_τ`. -/
lemma coe_V (hκ : M.MemPiMu κ) (s : S) : (M.V κ s : EReal) = M.value (.stationary κ) s :=
  (exists_V hκ).2.1 s

lemma V_eq (hκ : M.MemPiMu κ) (s : S) :
    M.V κ s = ∫ a, M.Q (M.V κ) (s, a) ∂κ s + M.τ * (klDiv (κ s) M.μ).toReal := by
  obtain ⟨f, hf, h⟩ := id hκ
  exact (congrFun ((policyBellman_iff hf h (isBdd_V hκ)).1 (exists_V hκ).2.2) s).symm

/-! ### The flat derivative -/

variable (M κ) in
/-- The bounded version `Q^π_τ + τ (f - ln ∫ exp f dμ) - V^π_τ` of the flat derivative at
`π = 𝛑(f)`. -/
def bddDeriv (f : S × A → ℝ) (x : S × A) : ℝ :=
  M.Q (M.V κ) x + M.τ * (f x - log (∫ a, exp (f (x.1, a)) ∂M.μ)) - M.V κ x.1

lemma isBdd_bddDeriv (h : M.IsGibbs κ f) : IsBdd (M.bddDeriv κ f) :=
  ((isBdd_Q (isBdd_V h.memPiMu)).add ((h.1.sub
    ((h.1.log_integral_exp M.μ).comp measurable_fst)).const_mul M.τ)).sub
    ((isBdd_V h.memPiMu).comp measurable_fst)

lemma flatDeriv_ae (h : M.IsGibbs κ f) (s : S) :
    (fun a ↦ M.flatDeriv κ (s, a)) =ᵐ[M.μ] fun a ↦ M.bddDeriv κ f (s, a) := by
  obtain ⟨C, hC⟩ := h.1.2
  have := log_rnDeriv_tilted_left_self (μ := M.μ)
    (integrable_exp_of_bdd (h.1.section_right s).1 fun a ↦ hC _)
  filter_upwards [this] with a ha
  simp only [flatDeriv, bddDeriv, llr, h.2 s]
  rw [ha]

/-- For `π, π' ∈ Π_μ` the divergence `KL(π(· | s) | π'(· | s))` is finite, and measurable and
bounded in `s`. -/
lemma klDiv_policy (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') :
    (∀ s, klDiv (κ s) (κ' s) ≠ ∞) ∧ IsBdd fun s ↦ (klDiv (κ s) (κ' s)).toReal := by
  obtain ⟨f, hf, h⟩ := hκ
  obtain ⟨f', hf', h'⟩ := hκ'
  obtain ⟨C, hC⟩ := hf'.2
  have key : ∀ s, κ s = (κ' s).tilted fun a ↦ f (s, a) - f' (s, a) := fun s ↦ by
    rw [h, h', tilted_tilted (integrable_exp_of_bdd (hf'.section_right s).1 fun a ↦ hC _)]
    congr 1
    ext a
    simp
  obtain ⟨h1, -, h2⟩ := klDiv_of_tilted (hf.sub hf') key
  exact ⟨h1, h2⟩

omit [IsMarkovKernel κ] in
/-- `∫ δV^{π'}_τ/δπ dπ` can be computed with the bounded version. -/
lemma integral_flatDeriv (hκ : M.MemPiMu κ) (h' : M.IsGibbs κ' f) (s : S) :
    ∫ a, M.flatDeriv κ' (s, a) ∂κ s = ∫ a, M.bddDeriv κ' f (s, a) ∂κ s :=
  let ⟨_, h⟩ := hκ
  integral_congr_ae ((h.absolutelyContinuous s).ae_eq (flatDeriv_ae h' s))

lemma isBdd_gap (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (L : ℝ) : IsBdd (M.gap L κ κ') := by
  obtain ⟨f, h'⟩ := id hκ'
  unfold gap
  simp_rw [integral_flatDeriv hκ h']
  exact ((isBdd_bddDeriv h').integral_kernel κ).add ((klDiv_policy hκ hκ').2.const_mul L)

/-- The chain rule `∫ ln (dπ'/dμ) dπ = KL(π | μ) - KL(π | π')`, in terms of the flat derivative. -/
lemma integral_flatDeriv_eq (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (s : S) :
    ∫ a, M.flatDeriv κ' (s, a) ∂κ s = ∫ a, M.Q (M.V κ') (s, a) ∂κ s
      + M.τ * ((klDiv (κ s) M.μ).toReal - (klDiv (κ s) (κ' s)).toReal) - M.V κ' s := by
  obtain ⟨f', h'⟩ := id hκ'
  obtain ⟨f, h⟩ := id hκ
  obtain ⟨C, hC⟩ := h'.1.2
  obtain ⟨D, hD⟩ := h.1.2
  have hQ := (isBdd_Q (M := M) (isBdd_V hκ')).section_right s
  have hf's := h'.1.section_right s
  have he := integrable_exp_of_bdd (μ := M.μ) hf's.1 fun a ↦ hC _
  have hllr : Integrable (llr (κ s) M.μ) (κ s) := by
    rw [h.2 s]; exact integrable_llr_tilted (h.1.section_right s).1 fun a ↦ hD _
  have h1 : (klDiv (κ s) (κ' s)).toReal = (klDiv (κ s) M.μ).toReal - ∫ a, f' (s, a) ∂κ s
      + log (∫ a, exp (f' (s, a)) ∂M.μ) := by
    rw [toReal_klDiv_of_measure_eq
        ((h.absolutelyContinuous s).trans (h'.absolutelyContinuous' s)) (by simp),
      toReal_klDiv_of_measure_eq (h.absolutelyContinuous s) (by simp), h'.2 s,
      integral_llr_tilted_right (h.absolutelyContinuous s) (hf's.integrable _) he hllr]
  rw [integral_flatDeriv hκ h', h1]
  simp only [bddDeriv]
  generalize log (∫ a, exp (f' (s, a)) ∂M.μ) = l
  have i1 : Integrable (fun a ↦ f' (s, a) - l) (κ s) :=
    (hf's.integrable _).sub (integrable_const _)
  have i2 : Integrable (fun a ↦ M.Q (M.V κ') (s, a) + M.τ * (f' (s, a) - l)) (κ s) :=
    (hQ.integrable _).add (i1.const_mul _)
  rw [integral_sub i2 (integrable_const _), integral_add (hQ.integrable _) (i1.const_mul _),
    integral_const_mul, integral_sub (hf's.integrable _) (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- `∫ δV^π_τ/δπ (s, a) π(da | s) = 0`. -/
lemma integral_flatDeriv_self (hκ : M.MemPiMu κ) (s : S) :
    ∫ a, M.flatDeriv κ (s, a) ∂κ s = 0 := by
  rw [integral_flatDeriv_eq hκ hκ, klDiv_self, V_eq hκ s]
  simp [← V_eq hκ s]

/-! ### Performance difference -/

/-- `V^π - V^{π'} = gap_τ + γ P_π (V^π - V^{π'})`. -/
lemma V_sub_eq (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (s : S) :
    M.V κ s - M.V κ' s = M.gap M.τ κ κ' s
      + M.γ * ∫ s', (M.V κ s' - M.V κ' s') ∂M.stateKernel κ s := by
  have hV := isBdd_V hκ
  have hV' := isBdd_V hκ'
  have hQ := (isBdd_Q (M := M) hV).section_right s
  have hQ' := (isBdd_Q (M := M) hV').section_right s
  have key : ∫ a, M.Q (M.V κ) (s, a) ∂κ s - ∫ a, M.Q (M.V κ') (s, a) ∂κ s
      = M.γ * ∫ s', (M.V κ s' - M.V κ' s') ∂M.stateKernel κ s := by
    rw [M.integral_stateKernel (hV.sub hV'), ← integral_const_mul,
      ← integral_sub (hQ.integrable _) (hQ'.integrable _)]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    simp only [Q]
    rw [integral_sub (hV.integrable _) (hV'.integrable _)]
    ring
  rw [gap, integral_flatDeriv_eq hκ hκ', ← key]
  linarith [V_eq hκ s]

/-- The performance difference lemma, with the flat derivative and without the factor
`(1 - γ)⁻¹`. -/
lemma integral_gap (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (ρ : Measure S)
    [IsProbabilityMeasure ρ] :
    ∫ s, M.gap M.τ κ κ' s ∂M.occ κ ρ
      = (1 - M.γ) * (∫ s, M.V κ s ∂ρ - ∫ s, M.V κ' s ∂ρ) := by
  rw [← integral_sub ((isBdd_V hκ).integrable _) ((isBdd_V hκ').integrable _)]
  exact (M.resolvent ρ ((isBdd_V hκ).sub (isBdd_V hκ')) (isBdd_gap hκ hκ' _)
    (V_sub_eq hκ hκ')).symm

/-- **Lemma 2.3** (performance difference). For `ρ ∈ 𝒫(S)` and `π, π' ∈ Π_μ`,
`V^π_τ(ρ) - V^{π'}_τ(ρ) = (1 - γ)⁻¹ ∫ [∫ (Q^{π'}_τ + τ ln (dπ'/dμ)) (π - π')(da | s)
  + τ KL(π(· | s) | π'(· | s))] d^π_ρ(ds)`. -/
theorem performance_difference (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') (ρ : Measure S)
    [IsProbabilityMeasure ρ] :
    ∫ s, M.V κ s ∂ρ - ∫ s, M.V κ' s ∂ρ = 1 / (1 - M.γ) * ∫ s,
      ((∫ a, (M.Q (M.V κ') (s, a) + M.τ * llr (κ' s) M.μ a) ∂κ s
        - ∫ a, (M.Q (M.V κ') (s, a) + M.τ * llr (κ' s) M.μ a) ∂κ' s)
        + M.τ * (klDiv (κ s) (κ' s)).toReal) ∂M.occ κ ρ := by
  obtain ⟨f', h'⟩ := id hκ'
  have hsub : ∀ (η : Kernel S A) [IsMarkovKernel η], M.MemPiMu η → ∀ s,
      ∫ a, (M.Q (M.V κ') (s, a) + M.τ * llr (κ' s) M.μ a) ∂η s
        = ∫ a, M.flatDeriv κ' (s, a) ∂η s + M.V κ' s := fun η _ hη s ↦ by
    obtain ⟨g, hg⟩ := id hη
    have hi : Integrable (fun a ↦ M.flatDeriv κ' (s, a)) (η s) :=
      (((isBdd_bddDeriv h').section_right s).integrable _).congr
        ((hg.absolutelyContinuous s).ae_eq (flatDeriv_ae h' s)).symm
    have : ∫ a, (M.flatDeriv κ' (s, a) + M.V κ' s) ∂η s
        = ∫ a, M.flatDeriv κ' (s, a) ∂η s + M.V κ' s := by
      rw [integral_add hi (integrable_const _)]; simp
    rw [← this]
    exact integral_congr_ae (.of_forall fun a ↦ by simp [flatDeriv])
  have hg : ∀ s, (∫ a, (M.Q (M.V κ') (s, a) + M.τ * llr (κ' s) M.μ a) ∂κ s
        - ∫ a, (M.Q (M.V κ') (s, a) + M.τ * llr (κ' s) M.μ a) ∂κ' s)
        + M.τ * (klDiv (κ s) (κ' s)).toReal = M.gap M.τ κ κ' s := fun s ↦ by
    rw [hsub κ hκ, hsub κ' hκ', integral_flatDeriv_self hκ', gap]; ring
  simp_rw [hg]
  rw [integral_gap hκ hκ', ← mul_assoc, one_div, inv_mul_cancel₀ M.one_sub_γ_pos.ne', one_mul]

/-- If `gap_τ ≤ 0` everywhere, then `V^π ≤ V^{π'}` everywhere. -/
lemma V_le_of_gap_nonpos (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ')
    (h : ∀ s, M.gap M.τ κ κ' s ≤ 0) (s : S) : M.V κ s ≤ M.V κ' s := by
  have h1 := integral_gap hκ hκ' (Measure.dirac s)
  rw [integral_dirac' _ _ (isBdd_V hκ).1.stronglyMeasurable,
    integral_dirac' _ _ (isBdd_V hκ').1.stronglyMeasurable] at h1
  have h2 : (1 - M.γ) * (M.V κ s - M.V κ' s) ≤ 0 := h1 ▸ integral_nonpos h
  nlinarith [M.one_sub_γ_pos]

/-- **Lemma 4.11** (L-smoothness). If `gap_τ ≤ 0` everywhere, then `V^π - V^{π'} ≤ gap_τ`. -/
theorem V_sub_le_gap (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ')
    (h : ∀ s, M.gap M.τ κ κ' s ≤ 0) (s : S) :
    M.V κ s - M.V κ' s ≤ M.gap M.τ κ κ' s := by
  have h1 : ∫ s', (M.V κ s' - M.V κ' s') ∂M.stateKernel κ s ≤ 0 :=
    integral_nonpos fun s' ↦ sub_nonpos.2 (V_le_of_gap_nonpos hκ hκ' h s')
  have h2 := mul_nonneg M.γ_nonneg (neg_nonneg.2 h1)
  linarith [V_sub_eq hκ hκ' s]

end RegMDP

end FisherRaoMDP
