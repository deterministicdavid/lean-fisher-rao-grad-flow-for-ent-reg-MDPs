module

public import FisherRaoMDP.Defs

/-!
# The Bellman operators

* `RegMDP.bellmanOp`: `T_τ v(s) = -τ log ∫ exp (-Q_v(s, a) / τ) μ(da)`, whose fixed points in
  `B_b(S)` are the bounded solutions of the Bellman equation;
* `RegMDP.policyOp`: `L^κ_τ v(s) = ∫ Q_v(s, a) κ(da | s) + τ KL(κ(· | s) | μ)`, whose fixed points
  are the bounded solutions of the on-policy Bellman equation.

Both contract the supremum distance by `γ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

section Softmin

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {q q' : α → ℝ}
  {C C' δ τ : ℝ}

lemma abs_softmin_le (hτ : 0 < τ) (hq : Measurable q) (hC : ∀ x, |q x| ≤ C) :
    |softmin τ μ q| ≤ C := by
  have h := abs_log_integral_exp_le (μ := μ) (g := fun x ↦ -τ⁻¹ * q x) (by fun_prop) (bdd_scale hC)
  rw [softmin, abs_mul, abs_neg, abs_of_pos hτ]
  refine (mul_le_mul_of_nonneg_left h hτ.le).trans_eq ?_
  rw [abs_of_pos (inv_pos.2 hτ)]
  field_simp

lemma softmin_le_add (hτ : 0 < τ) (hq : Measurable q) (hC : ∀ x, |q x| ≤ C)
    (hq' : Measurable q') (hC' : ∀ x, |q' x| ≤ C') (h : ∀ x, q x ≤ q' x + δ) :
    softmin τ μ q ≤ softmin τ μ q' + δ := by
  have hg : Measurable fun x ↦ -τ⁻¹ * q x := by fun_prop
  have hg' : Measurable fun x ↦ -τ⁻¹ * q' x := by fun_prop
  have hle : exp (-τ⁻¹ * δ) * ∫ x, exp (-τ⁻¹ * q' x) ∂μ ≤ ∫ x, exp (-τ⁻¹ * q x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono ((integrable_exp_of_bdd hg' (bdd_scale hC')).const_mul _)
      (integrable_exp_of_bdd hg (bdd_scale hC)) fun x ↦ ?_
    simp only [← exp_add]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (h x) (inv_pos.2 hτ).le
    linarith
  have hpos := integral_exp_pos_of_bdd (μ := μ) hg' (bdd_scale hC')
  have hlog := log_le_log (by positivity) hle
  rw [log_mul (exp_pos _).ne' hpos.ne', log_exp] at hlog
  have := mul_le_mul_of_nonneg_left hlog hτ.le
  rw [mul_add, ← mul_assoc, mul_neg, mul_inv_cancel₀ hτ.ne'] at this
  rw [softmin, softmin]
  linarith

lemma abs_softmin_sub_le (hτ : 0 < τ) (hq : Measurable q) (hC : ∀ x, |q x| ≤ C)
    (hq' : Measurable q') (hC' : ∀ x, |q' x| ≤ C') (h : ∀ x, |q x - q' x| ≤ δ) :
    |softmin τ μ q - softmin τ μ q'| ≤ δ := by
  have h1 := softmin_le_add (μ := μ) (δ := δ) hτ hq hC hq' hC' fun x ↦ by
    linarith [(abs_le.1 (h x)).2]
  have h2 := softmin_le_add (μ := μ) (δ := δ) hτ hq' hC' hq hC fun x ↦ by
    linarith [(abs_le.1 (h x)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Softmin

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- The kernel `s ↦ exp (g(s, a)) μ(da) / ∫ exp (g(s, a')) μ(da')`, denoted `𝛑(g)` in the paper. -/
def gibbsKernel (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → ℝ) (hg : Measurable g) :
    Kernel S A where
  toFun s := μ.tilted fun a ↦ g (s, a)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
    simp_rw [tilted_apply' μ _ ht]
    have h1 : Measurable fun s ↦ ∫ a, exp (g (s, a)) ∂μ :=
      (StronglyMeasurable.integral_prod_right' (f := fun x : S × A ↦ exp (g x))
        (by fun_prop : Measurable _).stronglyMeasurable).measurable
    exact Measurable.lintegral_prod_right'
      (f := fun x : S × A ↦ ENNReal.ofReal (exp (g x) / ∫ a, exp (g (x.1, a)) ∂μ))
      (hg.exp.div (h1.comp measurable_fst)).ennreal_ofReal

lemma gibbsKernel_apply (μ : Measure A) [IsProbabilityMeasure μ] {g : S × A → ℝ}
    (hg : Measurable g) (s : S) : gibbsKernel μ g hg s = μ.tilted fun a ↦ g (s, a) := rfl

lemma isMarkovKernel_gibbsKernel (μ : Measure A) [IsProbabilityMeasure μ] {g : S × A → ℝ}
    (hg : IsBdd g) : IsMarkovKernel (gibbsKernel μ g hg.1) := by
  obtain ⟨hm, C, hC⟩ := hg
  exact ⟨fun s ↦ isProbabilityMeasure_tilted
    (integrable_exp_of_bdd (g := fun a ↦ g (s, a)) (by fun_prop) fun a ↦ hC _)⟩

namespace RegMDP

variable {M : RegMDP S A}

lemma abs_Q_sub_le {u v : S → ℝ} (hu : IsBdd u) (hv : IsBdd v) {C : ℝ}
    (h : ∀ s, |u s - v s| ≤ C) (x : S × A) : |M.Q u x - M.Q v x| ≤ M.γ * C := by
  obtain ⟨hum, Cu, hCu⟩ := hu
  obtain ⟨hvm, Cv, hCv⟩ := hv
  have : M.Q u x - M.Q v x = M.γ * ∫ s', (u s' - v s') ∂M.P x := by
    rw [integral_sub (integrable_of_bdd hum hCu) (integrable_of_bdd hvm hCv), Q, Q]; ring
  rw [this, abs_mul, abs_of_nonneg M.γ_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd h) M.γ_nonneg

/-! ### The optimality operator -/

variable (M) in
/-- `T_τ v(s) = -τ log ∫ exp (-Q_v(s, a) / τ) μ(da)`. -/
def bellmanOp (v : S → ℝ) (s : S) : ℝ := softmin M.τ M.μ fun a ↦ M.Q v (s, a)

lemma isBdd_bellmanOp {v : S → ℝ} (hv : IsBdd v) : IsBdd (M.bellmanOp v) := by
  obtain ⟨hm, C, hC⟩ := isBdd_Q (M := M) hv
  refine ⟨?_, C, fun s ↦ abs_softmin_le M.τ_pos (by fun_prop) fun a ↦ hC _⟩
  have : Measurable fun s ↦ ∫ a, exp (-M.τ⁻¹ * M.Q v (s, a)) ∂M.μ :=
    (StronglyMeasurable.integral_prod_right' (f := fun x : S × A ↦ exp (-M.τ⁻¹ * M.Q v x))
      (by fun_prop : Measurable _).stronglyMeasurable).measurable
  unfold bellmanOp softmin
  fun_prop

/-- `T_τ v(s)` is the infimum on the right-hand side of the Bellman equation. -/
lemma bellmanOp_eq_iInf {v : S → ℝ} (hv : IsBdd v) (s : S) :
    (M.bellmanOp v s : EReal)
      = ⨅ m : ProbabilityMeasure A, regObj M.τ M.μ (fun a ↦ M.Q v (s, a)) m := by
  obtain ⟨hm, C, hC⟩ := isBdd_Q (M := M) hv
  exact softmin_eq_iInf M.τ_pos (by fun_prop) fun a ↦ hC _

lemma bellman_iff {v : S → ℝ} (hv : IsBdd v) : M.Bellman v ↔ M.bellmanOp v = v := by
  simp_rw [Bellman, ← bellmanOp_eq_iInf hv, EReal.coe_eq_coe_iff, funext_iff, eq_comm]

/-- The Bellman equation has exactly one bounded measurable solution. -/
theorem exists_unique_bellman (M : RegMDP S A) :
    ∃ v, IsBdd v ∧ M.Bellman v ∧ ∀ u, IsBdd u → M.Bellman u → u = v := by
  obtain ⟨v, hv, hfix, huniq⟩ := exists_unique_fixedPoint M.γ_nonneg M.γ_lt_one M.bellmanOp
    (fun u ↦ isBdd_bellmanOp) fun u v hu hv C h s ↦ by
      obtain ⟨hm, D, hD⟩ := isBdd_Q (M := M) hu
      obtain ⟨hm', D', hD'⟩ := isBdd_Q (M := M) hv
      exact abs_softmin_sub_le M.τ_pos (by fun_prop) (fun a ↦ hD _) (by fun_prop) (fun a ↦ hD' _)
        fun a ↦ abs_Q_sub_le hu hv h _
  exact ⟨v, hv, (bellman_iff hv).2 hfix, fun u hu h ↦ huniq u hu ((bellman_iff hu).1 h)⟩

/-! ### The policy operator -/

variable (M) in
/-- `L^κ_τ v(s) = ∫ Q_v(s, a) κ(da | s) + τ KL(κ(· | s) | μ)`. -/
def policyOp (κ : Kernel S A) (v : S → ℝ) (s : S) : ℝ :=
  ∫ a, M.Q v (s, a) ∂κ s + M.τ * (klDiv (κ s) M.μ).toReal

/-- If `KL(κ(· | s) | μ)` is bounded and measurable in `s`, then `L^κ_τ` has exactly one fixed point
in `B_b(S)`. -/
theorem exists_unique_policyOp (M : RegMDP S A) (κ : Kernel S A) [IsMarkovKernel κ]
    (hκ : IsBdd fun s ↦ (klDiv (κ s) M.μ).toReal) :
    ∃ v, IsBdd v ∧ M.policyOp κ v = v ∧ ∀ u, IsBdd u → M.policyOp κ u = u → u = v := by
  refine exists_unique_fixedPoint M.γ_nonneg M.γ_lt_one _ (fun u hu ↦ ?_) fun u v hu hv C h s ↦ ?_
  · obtain ⟨hm, C, hC⟩ := isBdd_Q (M := M) hu
    obtain ⟨hkm, D, hD⟩ := hκ
    refine ⟨(hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.add
      (hkm.const_mul _), C + M.τ * D, fun s ↦ (abs_add_le _ _).trans
        (add_le_add (abs_integral_le_of_bdd fun a ↦ hC _) ?_)⟩
    rw [abs_mul, abs_of_pos M.τ_pos]
    exact mul_le_mul_of_nonneg_left (hD s) M.τ_pos.le
  · obtain ⟨hm, D, hD⟩ := isBdd_Q (M := M) hu
    obtain ⟨hm', D', hD'⟩ := isBdd_Q (M := M) hv
    rw [policyOp, policyOp, add_sub_add_right_eq_sub,
      ← integral_sub (integrable_of_bdd (by fun_prop) fun a ↦ hD _)
        (integrable_of_bdd (by fun_prop) fun a ↦ hD' _)]
    exact abs_integral_le_of_bdd fun a ↦ abs_Q_sub_le hu hv h _

/-- For `κ ∈ Π_μ`, the bounded solutions of the on-policy Bellman equation are the fixed points of
`L^κ_τ`. -/
lemma policyBellman_iff {κ : Kernel S A} {f : S × A → ℝ} (hf : IsBdd f)
    (hκ : ∀ s, κ s = M.μ.tilted fun a ↦ f (s, a)) {v : S → ℝ} (hv : IsBdd v) :
    M.PolicyBellman κ v ↔ M.policyOp κ v = v := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hm, D, hD⟩ := isBdd_Q (M := M) hv
  have key : ∀ s, ∫ a, (M.c (s, a) + M.τ * llr (κ s) M.μ a + M.γ * ∫ s', v s' ∂M.P (s, a)) ∂κ s
      = M.policyOp κ v s := fun s ↦ by
    have hg : Measurable fun a ↦ f (s, a) := by fun_prop
    have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := M.μ) hg fun a ↦ hC _)
    rw [policyOp, hκ, toReal_klDiv_tilted hg fun a ↦ hC _, ← integral_const_mul,
      ← integral_add (integrable_of_bdd (by fun_prop) fun a ↦ hD _)
        ((integrable_llr_tilted hg fun a ↦ hC _).const_mul _)]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    simp only [Q]
    ring
  simp_rw [PolicyBellman, key, funext_iff, eq_comm]

end RegMDP

end FisherRaoMDP
