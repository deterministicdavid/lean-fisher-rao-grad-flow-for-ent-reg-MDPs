module

public import FisherRaoMDP.BddFunctions
public import FisherRaoMDP.MirrorDescent

/-!
# Differentiability of `Z ↦ V^{𝛑(Z)}_τ`

`RegMDP.hasFDerivAt_valueB`: the map `B_b(S × A) → B_b(S)`, `Z ↦ V^{𝛑(Z)}_τ`, is Fréchet
differentiable, with derivative
`h ↦ (1 - γ)⁻¹ ∫∫ δV^{𝛑(Z)}_τ/δπ (s', a) h(s', a) 𝛑(Z)(da | s') d^{𝛑(Z)}(ds' | s)`.

This is stronger than the Hadamard differentiability in Section 3 of the paper, and it is proved
differently: a second order expansion of the tilted measure is inserted into the performance
difference lemma.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

/-! ### Expansion of the tilted measure -/

section Tilted

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {w h : α → ℝ}
  {W δ : ℝ}

omit [MeasurableSpace α] in
lemma abs_exp_sub_le_sq {x : α} (hδ : |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    |exp (h x) - 1 - h x| ≤ δ ^ 2 :=
  (Real.abs_exp_sub_one_sub_id_le (hδ.trans hδ1)).trans (by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2)

/-- `∫ exp h dν = 1 + ∫ h dν + O(‖h‖²)`, and a lower bound. -/
lemma integral_exp_expansion (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    1 / 3 ≤ ∫ x, exp (h x) ∂ν ∧ |∫ x, exp (h x) ∂ν - 1 - ∫ x, h x ∂ν| ≤ δ ^ 2 := by
  have ih := integrable_of_bdd (μ := ν) hh hδ
  have ie := integrable_exp_of_bdd (μ := ν) hh hδ
  constructor
  · refine le_trans (b := exp (-1)) ?_
      ((Real.exp_le_exp.2 (by linarith)).trans (integral_exp_mem_Icc hh hδ).1)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
  · have hc : ∫ _, (1 : ℝ) ∂ν = 1 := by simp
    have : ∫ x, exp (h x) ∂ν - 1 - ∫ x, h x ∂ν = ∫ x, (exp (h x) - 1 - h x) ∂ν := by
      rw [integral_sub (f := fun x ↦ exp (h x) - 1) (g := h) (ie.sub (integrable_const _)) ih,
        integral_sub (f := fun x ↦ exp (h x)) (g := fun _ ↦ (1 : ℝ)) ie (integrable_const _), hc]
    rw [this]
    exact abs_integral_le_of_bdd fun x ↦ abs_exp_sub_le_sq (hδ x) hδ1

/-- Second order expansion of `h ↦ ∫ w d(ν.tilted h)` at `0`, uniform in `ν`. -/
lemma abs_integral_tilted_sub_sub_le (hw : Measurable w) (hW : ∀ x, |w x| ≤ W) (hh : Measurable h)
    (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    |∫ x, w x ∂(ν.tilted h) - ∫ x, w x ∂ν - (∫ x, w x * h x ∂ν - (∫ x, w x ∂ν) * ∫ x, h x ∂ν)|
      ≤ 18 * W * δ ^ 2 := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW x₀)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x₀)
  have iw := integrable_of_bdd (μ := ν) hw hW
  have ih := integrable_of_bdd (μ := ν) hh hδ
  have ie := integrable_exp_of_bdd (μ := ν) hh hδ
  have bwh : ∀ x, |w x * h x| ≤ W * δ := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hW x) (hδ x) (abs_nonneg _) hW0
  have iwh := integrable_of_bdd (μ := ν) (hw.mul hh) bwh
  have hr : ∀ x, |exp (h x) - 1 - h x| ≤ δ ^ 2 := fun x ↦ abs_exp_sub_le_sq (hδ x) hδ1
  have iwe : Integrable (fun x ↦ exp (h x) * w x) ν :=
    integrable_of_bdd (C := exp δ * W) (by fun_prop) fun x ↦ by
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le (hδ x))) (hW x) (abs_nonneg _)
        (Real.exp_pos _).le
  set N := ∫ x, exp (h x) ∂ν
  set m := ∫ x, w x ∂ν
  set H := ∫ x, h x ∂ν
  set a := ∫ x, w x * h x ∂ν
  obtain ⟨h3, r1⟩ : 1 / 3 ≤ N ∧ |N - 1 - H| ≤ δ ^ 2 := integral_exp_expansion hh hδ hδ1
  have e1 : ∫ x, w x ∂(ν.tilted h) = (∫ x, exp (h x) * w x ∂ν) / N := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (.of_forall fun x ↦ by simp only [smul_eq_mul]; ring)
  have r2 : |(∫ x, exp (h x) * w x ∂ν) - m - a| ≤ W * δ ^ 2 := by
    have : (∫ x, exp (h x) * w x ∂ν) - m - a = ∫ x, w x * (exp (h x) - 1 - h x) ∂ν := by
      rw [← integral_sub iwe iw, ← integral_sub (f := fun x ↦ exp (h x) * w x - w x)
        (g := fun x ↦ w x * h x) (iwe.sub iw) iwh]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [this]
    exact abs_integral_le_of_bdd fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hW x) (hr x) (abs_nonneg _) hW0
  have bm : |m| ≤ W := abs_integral_le_of_bdd hW
  have bH : |H| ≤ δ := abs_integral_le_of_bdd hδ
  have ba : |a| ≤ W * δ := abs_integral_le_of_bdd bwh
  have hN0 : 0 < N := by linarith
  have hcov : |a - m * H| ≤ 2 * W * δ := by
    calc |a - m * H| ≤ |a| + |m| * |H| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ W * δ + W * δ := add_le_add ba (mul_le_mul bm bH (abs_nonneg _) hW0)
      _ = _ := by ring
  have hN1 : |1 - N| ≤ 2 * δ := by
    have : |1 - N| ≤ |N - 1 - H| + |H| := by
      rw [show 1 - N = -((N - 1 - H) + H) by ring, abs_neg]; exact abs_add_le _ _
    nlinarith
  rw [e1]
  have id : (∫ x, exp (h x) * w x ∂ν) / N - m - (a - m * H)
      = ((1 - N) * (a - m * H) + ((∫ x, exp (h x) * w x ∂ν) - m - a) - (N - 1 - H) * m) / N := by
    field_simp; ring
  rw [id, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  have t1 : |(1 - N) * (a - m * H)| ≤ 2 * δ * (2 * W * δ) := by
    rw [abs_mul]; exact mul_le_mul hN1 hcov (abs_nonneg _) (by positivity)
  have t2 : |(N - 1 - H) * m| ≤ δ ^ 2 * W := by
    rw [abs_mul]; exact mul_le_mul r1 bm (abs_nonneg _) (by positivity)
  have := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 r2)) t2)
  have h6 : 6 * W * δ ^ 2 ≤ 18 * W * δ ^ 2 * N := by nlinarith [mul_nonneg hW0 (sq_nonneg δ)]
  linarith

/-- First order estimate for `h ↦ ∫ w d(ν.tilted h)` at `0`. -/
lemma abs_integral_tilted_sub_le (hw : Measurable w) (hW : ∀ x, |w x| ≤ W) (hh : Measurable h)
    (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    |∫ x, w x ∂(ν.tilted h) - ∫ x, w x ∂ν| ≤ 20 * W * δ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW x₀)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x₀)
  have h1 := abs_integral_tilted_sub_sub_le (ν := ν) hw hW hh hδ hδ1
  have h2 : |∫ x, w x * h x ∂ν| ≤ W * δ := abs_integral_le_of_bdd fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hW x) (hδ x) (abs_nonneg _) hW0
  have h3 : |(∫ x, w x ∂ν) * ∫ x, h x ∂ν| ≤ W * δ := by
    rw [abs_mul]
    exact mul_le_mul (abs_integral_le_of_bdd hW) (abs_integral_le_of_bdd hδ) (abs_nonneg _) hW0
  have h4 : 18 * W * δ ^ 2 ≤ 18 * W * δ := by nlinarith [mul_nonneg hW0 hδ0]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Jensen's inequality `∫ h dν ≤ log ∫ exp h dν`. -/
lemma integral_le_log_integral_exp (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) :
    ∫ x, h x ∂ν ≤ log (∫ x, exp (h x) ∂ν) :=
  (Real.le_log_iff_exp_le (integral_exp_pos_of_bdd hh hδ)).2
    (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) (integrable_of_bdd hh hδ) (integrable_exp_of_bdd hh hδ))

/-- `KL(ν.tilted h | ν) = O(‖h‖²)`. -/
lemma toReal_klDiv_tilted_le_sq (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    (klDiv (ν.tilted h) ν).toReal ≤ 20 * δ ^ 2 := by
  rw [toReal_klDiv_tilted hh hδ, integral_llr_tilted hh hδ]
  have h1 := le_of_abs_le (abs_integral_tilted_sub_le (ν := ν) hh hδ hh hδ hδ1)
  have h2 := integral_le_log_integral_exp (ν := ν) hh hδ
  nlinarith

/-- `0 ≤ log ∫ exp h dν - ∫ h dν = O(‖h‖²)`. -/
lemma log_integral_exp_sub_le_sq (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    log (∫ x, exp (h x) ∂ν) - ∫ x, h x ∂ν ≤ 20 * δ ^ 2 := by
  have h0 : 0 ≤ (klDiv (ν.tilted h) ν).toReal := ENNReal.toReal_nonneg
  rw [toReal_klDiv_tilted hh hδ, integral_llr_tilted hh hδ] at h0
  have h1 := le_of_abs_le (abs_integral_tilted_sub_le (ν := ν) hh hδ hh hδ hδ1)
  nlinarith

end Tilted

/-- A quadratic remainder gives Fréchet differentiability. -/
lemma hasFDerivAt_of_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {φ' : E →L[ℝ] F} {x : E} {C : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → ‖φ (x + v) - φ x - φ' v‖ ≤ C * ‖v‖ ^ 2) : HasFDerivAt φ φ' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : E ↦ ‖v‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine .of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos] with v hv
  simpa using h v (by simpa using hv)

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable (M : RegMDP S A)

/-! ### Policies, value functions and flat derivatives as maps on `B_b(S × A)` -/

/-- The policy `𝛑(Z)(da | s) ∝ exp (Z(s, a)) μ(da)` for `Z ∈ B_b(S × A)`. -/
def policyB (Z : Bb (S × A)) : Kernel S A := M.piOf ⟨Z, Z.isBdd⟩

instance (Z : Bb (S × A)) : IsMarkovKernel (M.policyB Z) := by unfold policyB; infer_instance

lemma isGibbs_policyB (Z : Bb (S × A)) : M.IsGibbs (M.policyB Z) Z := isGibbs_piOf ⟨Z, Z.isBdd⟩

lemma memPiMu_policyB (Z : Bb (S × A)) : M.MemPiMu (M.policyB Z) := (M.isGibbs_policyB Z).memPiMu

/-- `Π_μ` is the range of `𝛑`. -/
lemma memPiMu_iff_exists_policyB {κ : Kernel S A} : M.MemPiMu κ ↔ ∃ Z, κ = M.policyB Z :=
  ⟨fun ⟨f, hf, h⟩ ↦ ⟨.mk f hf, Kernel.ext h⟩, fun ⟨Z, h⟩ ↦ h ▸ M.memPiMu_policyB Z⟩

/-- The value function `V^{𝛑(Z)}_τ` as an element of `B_b(S)`. -/
def valueB (Z : Bb (S × A)) : Bb S := .mk (M.V (M.policyB Z)) (isBdd_V (M.memPiMu_policyB Z))

@[simp] lemma valueB_apply (Z : Bb (S × A)) (s : S) : M.valueB Z s = M.V (M.policyB Z) s := rfl

/-- The flat derivative `δV^{𝛑(Z)}_τ/δπ` as an element of `B_b(S × A)`. -/
def gradB (Z : Bb (S × A)) : Bb (S × A) :=
  .mk (M.bddDeriv (M.policyB Z) Z) (isBdd_bddDeriv (M.isGibbs_policyB Z))

lemma gradB_apply (Z : Bb (S × A)) (x : S × A) : M.gradB Z x = M.Q (M.valueB Z) x
    + M.τ * (Z x - log (∫ a, exp (Z (x.1, a)) ∂M.μ)) - M.valueB Z x.1 := rfl

lemma gradB_ae (Z : Bb (S × A)) (s : S) :
    (fun a ↦ M.flatDeriv (M.policyB Z) (s, a)) =ᵐ[M.policyB Z s] fun a ↦ M.gradB Z (s, a) :=
  ((M.isGibbs_policyB Z).absolutelyContinuous s).ae_eq (flatDeriv_ae (M.isGibbs_policyB Z) s)

lemma integral_gradB (Z : Bb (S × A)) {κ : Kernel S A} (hκ : M.MemPiMu κ) (s : S) :
    ∫ a, M.gradB Z (s, a) ∂κ s = ∫ a, M.flatDeriv (M.policyB Z) (s, a) ∂κ s :=
  (integral_flatDeriv hκ (M.isGibbs_policyB Z) s).symm

lemma integral_gradB_self (Z : Bb (S × A)) (s : S) :
    ∫ a, M.gradB Z (s, a) ∂M.policyB Z s = 0 := by
  rw [M.integral_gradB Z (M.memPiMu_policyB Z), integral_flatDeriv_self (M.memPiMu_policyB Z)]

lemma policyB_add (Z h : Bb (S × A)) (s : S) :
    M.policyB (Z + h) s = (M.policyB Z s).tilted fun a ↦ h (s, a) := by
  obtain ⟨hm, C, hC⟩ := Z.isBdd.section_right s
  rw [(M.isGibbs_policyB (Z + h)).2 s, (M.isGibbs_policyB Z).2 s,
    tilted_tilted (integrable_exp_of_bdd hm hC)]
  rfl

/-! ### The resolvent as an operator on `B_b(S)` -/

variable {M} in
/-- The function `U(s) = (1 - γ)⁻¹ ∫ F dd^π(· | s)` is bounded and measurable, and it solves
`U = F + γ P_π U`. -/
lemma resolvent_spec (κ : Kernel S A) [IsMarkovKernel κ] {F : S → ℝ} (hF : IsBdd F) :
    IsBdd (fun s ↦ 1 / (1 - M.γ) * ∫ s', F s' ∂M.occ κ (Measure.dirac s)) ∧
      ∀ s, 1 / (1 - M.γ) * ∫ s', F s' ∂M.occ κ (Measure.dirac s) = F s
        + M.γ * ∫ s₁, 1 / (1 - M.γ) * ∫ s', F s' ∂M.occ κ (Measure.dirac s₁)
          ∂M.stateKernel κ s := by
  have hP : ∀ {U : S → ℝ}, IsBdd U → IsBdd fun s ↦ ∫ s', U s' ∂M.stateKernel κ s :=
    fun {U} ⟨hm, C, hC⟩ ↦ ⟨(hm.stronglyMeasurable.integral_kernel (κ := M.stateKernel κ)).measurable,
      C, fun s ↦ abs_integral_le_of_bdd hC⟩
  obtain ⟨U, hU, hfix, -⟩ := exists_unique_fixedPoint M.γ_nonneg M.γ_lt_one
    (fun U s ↦ F s + M.γ * ∫ s', U s' ∂M.stateKernel κ s)
    (fun U hU ↦ hF.add ((hP hU).const_mul _)) fun u v hu hv C h s ↦ by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (hu.integrable _) (hv.integrable _),
        abs_mul, abs_of_nonneg M.γ_nonneg]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd h) M.γ_nonneg
  have h : (fun s ↦ 1 / (1 - M.γ) * ∫ s', F s' ∂M.occ κ (Measure.dirac s)) = U := by
    ext s
    have h1 := M.resolvent (Measure.dirac s) hU hF fun s ↦ (congrFun hfix s).symm
    rw [integral_dirac' _ _ hU.1.stronglyMeasurable] at h1
    rw [← h1, ← mul_assoc, one_div, inv_mul_cancel₀ M.one_sub_γ_pos.ne', one_mul]
  refine ⟨h ▸ hU, fun s ↦ ?_⟩
  rw [h]
  exact (congrFun h s).trans (congrFun hfix s).symm

variable {M} in
/-- `s ↦ (1 - γ)⁻¹ ∫ F dd^π(· | s)` is bounded and measurable. -/
lemma isBdd_integral_occ (κ : Kernel S A) [IsMarkovKernel κ] {F : S → ℝ} (hF : IsBdd F) :
    IsBdd fun s ↦ 1 / (1 - M.γ) * ∫ s', F s' ∂M.occ κ (Measure.dirac s) :=
  (resolvent_spec κ hF).1

lemma isBdd_mul {X : Type*} [MeasurableSpace X] (g h : Bb X) : IsBdd fun x ↦ g x * h x :=
  ⟨g.isBdd.1.mul h.isBdd.1, ‖g‖ * ‖h‖, fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul (g.abs_apply_le x) (h.abs_apply_le x) (abs_nonneg _) (norm_nonneg _)⟩

lemma isBdd_integral_mul (κ : Kernel S A) [IsMarkovKernel κ] (g h : Bb (S × A)) :
    IsBdd fun s ↦ ∫ a, g (s, a) * h (s, a) ∂κ s := (isBdd_mul g h).integral_kernel κ

lemma abs_integral_mul_le (κ : Kernel S A) [IsMarkovKernel κ] (g h : Bb (S × A)) (s : S) :
    |∫ a, g (s, a) * h (s, a) ∂κ s| ≤ ‖g‖ * ‖h‖ :=
  abs_integral_le_of_bdd fun a ↦ by
    rw [abs_mul]
    exact mul_le_mul (g.abs_apply_le _) (h.abs_apply_le _) (abs_nonneg _) (norm_nonneg _)

/-- The derivative of `Z ↦ V^{𝛑(Z)}_τ` at `Z` in the direction `h`:
`(1 - γ)⁻¹ ∫∫ δV^{𝛑(Z)}_τ/δπ (s', a) h(s', a) 𝛑(Z)(da | s') d^{𝛑(Z)}(ds' | s)`. -/
def dvalueB (Z : Bb (S × A)) : Bb (S × A) →L[ℝ] Bb S :=
  LinearMap.mkContinuous
    { toFun h := .mk (fun s ↦ 1 / (1 - M.γ) * ∫ s', ∫ a, M.gradB Z (s', a) * h (s', a)
          ∂M.policyB Z s' ∂M.occ (M.policyB Z) (Measure.dirac s))
        (isBdd_integral_occ _ (isBdd_integral_mul _ _ h))
      map_add' h k := by
        ext s
        have i := fun (h : Bb (S × A)) s ↦
          ((isBdd_mul (M.gradB Z) h).section_right s).integrable (M.policyB Z s)
        simp only [Bb.mk_apply, Bb.add_apply, mul_add]
        rw [← mul_add, ← integral_add ((isBdd_integral_mul _ _ h).integrable _)
          ((isBdd_integral_mul _ _ k).integrable _)]
        congr 1
        exact integral_congr_ae (.of_forall fun s ↦ integral_add (i h s) (i k s))
      map_smul' r h := by
        ext s
        simp only [Bb.mk_apply, Bb.smul_apply, RingHom.id_apply]
        rw [mul_left_comm r]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        simp only
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun a ↦ by ring) }
    (1 / (1 - M.γ) * ‖M.gradB Z‖) fun h ↦ by
      have h0 : 0 ≤ 1 / (1 - M.γ) := one_div_nonneg.2 M.one_sub_γ_pos.le
      refine Bb.norm_le (by positivity) fun s ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Bb.mk_apply]
      rw [abs_mul, abs_of_nonneg h0, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_le_of_bdd fun s ↦ abs_integral_mul_le _ _ _ s) h0

lemma dvalueB_apply (Z h : Bb (S × A)) (s : S) : M.dvalueB Z h s
    = 1 / (1 - M.γ) * ∫ s', ∫ a, M.gradB Z (s', a) * h (s', a)
        ∂M.policyB Z s' ∂M.occ (M.policyB Z) (Measure.dirac s) := rfl

lemma norm_dvalueB_le (Z : Bb (S × A)) : ‖M.dvalueB Z‖ ≤ 1 / (1 - M.γ) * ‖M.gradB Z‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (one_div_nonneg.2 M.one_sub_γ_pos.le) (norm_nonneg _)) _

/-! ### The quadratic estimate -/

/-- `gap_τ(𝛑(Z + h), 𝛑(Z)) = ∫ δV/δπ h d𝛑(Z) + O(‖h‖²)`. -/
lemma abs_gap_sub_le (Z h : Bb (S × A)) (hh : ‖h‖ ≤ 1) (s : S) :
    |M.gap M.τ (M.policyB (Z + h)) (M.policyB Z) s
      - ∫ a, M.gradB Z (s, a) * h (s, a) ∂M.policyB Z s|
      ≤ (18 * ‖M.gradB Z‖ + 20 * M.τ) * ‖h‖ ^ 2 := by
  have hm := (h.isBdd.section_right s).1
  have hδ : ∀ a, |h (s, a)| ≤ ‖h‖ := fun a ↦ h.abs_apply_le _
  have h1 := abs_integral_tilted_sub_sub_le (ν := M.policyB Z s)
    ((M.gradB Z).isBdd.section_right s).1 (fun a ↦ (M.gradB Z).abs_apply_le _) hm hδ hh
  have h2 := toReal_klDiv_tilted_le_sq (ν := M.policyB Z s) hm hδ hh
  have h3 : 0 ≤ (klDiv ((M.policyB Z s).tilted fun a ↦ h (s, a)) (M.policyB Z s)).toReal :=
    ENNReal.toReal_nonneg
  rw [M.integral_gradB_self, zero_mul, sub_zero, sub_zero] at h1
  rw [gap, ← M.integral_gradB Z (M.memPiMu_policyB _), policyB_add]
  have h4 := mul_le_mul_of_nonneg_left h2 M.τ_pos.le
  have h5 := mul_nonneg M.τ_pos.le h3
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2]

/-- `V^{𝛑(Z + h)}_τ - V^{𝛑(Z)}_τ = O(‖h‖)`. -/
lemma abs_V_sub_le (Z h : Bb (S × A)) (hh : ‖h‖ ≤ 1) (s : S) :
    |M.V (M.policyB (Z + h)) s - M.V (M.policyB Z) s|
      ≤ 1 / (1 - M.γ) * ((19 * ‖M.gradB Z‖ + 20 * M.τ) * ‖h‖) := by
  have hZ := M.memPiMu_policyB Z
  have hZh := M.memPiMu_policyB (Z + h)
  have h1 := integral_gap hZh hZ (Measure.dirac s)
  rw [integral_dirac' _ _ (isBdd_V hZh).1.stronglyMeasurable,
    integral_dirac' _ _ (isBdd_V hZ).1.stronglyMeasurable] at h1
  have h2 : ∀ s, |M.gap M.τ (M.policyB (Z + h)) (M.policyB Z) s|
      ≤ (19 * ‖M.gradB Z‖ + 20 * M.τ) * ‖h‖ := fun s ↦ by
    have h3 := M.abs_gap_sub_le Z h hh s
    have h4 := abs_integral_mul_le (M.policyB Z) (M.gradB Z) h s
    have h5 : (18 * ‖M.gradB Z‖ + 20 * M.τ) * ‖h‖ ^ 2 ≤ (18 * ‖M.gradB Z‖ + 20 * M.τ) * ‖h‖ :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg h])
        (by have := M.τ_pos; positivity)
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h6 := abs_integral_le_of_bdd (μ := M.occ (M.policyB (Z + h)) (Measure.dirac s)) h2
  rw [h1, abs_mul, abs_of_pos M.one_sub_γ_pos] at h6
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ M.one_sub_γ_pos]
  linarith

/-- **Differentiability of the value function**: `Z ↦ V^{𝛑(Z)}_τ` is Fréchet differentiable from
`B_b(S × A)` to `B_b(S)`. Compare Proposition 3.8 of the paper. -/
theorem hasFDerivAt_valueB (Z : Bb (S × A)) : HasFDerivAt M.valueB (M.dvalueB Z) Z := by
  have hγ := M.one_sub_γ_pos
  have hτ := M.τ_pos
  set G := ‖M.gradB Z‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  set B := 1 / (1 - M.γ) * (19 * G + 20 * M.τ) with hB
  have hB0 : 0 ≤ B := by have := one_div_nonneg.2 hγ.le; positivity
  refine hasFDerivAt_of_sq (C := 1 / (1 - M.γ) * (18 * G + 20 * M.τ + M.γ * (20 * B)))
    fun h hh ↦ ?_
  have hγ' := M.γ_nonneg
  have hinv := one_div_nonneg.2 hγ.le
  refine Bb.norm_le (by positivity) fun s ↦ ?_
  have hZ := M.memPiMu_policyB Z
  have hZh := M.memPiMu_policyB (Z + h)
  -- `W = V^{𝛑(Z + h)} - V^{𝛑(Z)}` solves `W = F + γ P_{𝛑(Z)} W` with `F ≈ ∫ δV/δπ h d𝛑(Z)`
  let W : S → ℝ := fun s ↦ M.V (M.policyB (Z + h)) s - M.V (M.policyB Z) s
  have hW : IsBdd W := (isBdd_V hZh).sub (isBdd_V hZ)
  have hWb : ∀ s, |W s| ≤ B * ‖h‖ := fun s ↦ (M.abs_V_sub_le Z h hh s).trans_eq (by rw [hB]; ring)
  have hPW : IsBdd fun s ↦ ∫ s', W s' ∂M.stateKernel (M.policyB Z) s :=
    ⟨(hW.1.stronglyMeasurable.integral_kernel (κ := M.stateKernel (M.policyB Z))).measurable,
      _, fun s ↦ abs_integral_le_of_bdd hWb⟩
  let F : S → ℝ := fun s ↦ W s - M.γ * ∫ s', W s' ∂M.stateKernel (M.policyB Z) s
  have hF : IsBdd F := hW.sub (hPW.const_mul _)
  have hres := M.resolvent (κ := M.policyB Z) (Measure.dirac s) hW hF fun s ↦ by simp [F]
  rw [integral_dirac' _ _ hW.1.stronglyMeasurable] at hres
  have hGb := isBdd_integral_mul (M.policyB Z) (M.gradB Z) h
  have hFb : ∀ s, |F s - ∫ a, M.gradB Z (s, a) * h (s, a) ∂M.policyB Z s|
      ≤ (18 * G + 20 * M.τ + M.γ * (20 * B)) * ‖h‖ ^ 2 := fun s ↦ by
    have h1 := V_sub_eq hZh hZ s
    have h2 := M.abs_gap_sub_le Z h hh s
    rw [M.integral_stateKernel hW] at h1
    have hw : IsBdd fun a ↦ ∫ s', W s' ∂M.P (s, a) :=
      ⟨(hW.1.stronglyMeasurable.integral_kernel (κ := M.P)).measurable.comp measurable_prodMk_left,
        _, fun a ↦ abs_integral_le_of_bdd hWb⟩
    have h3 := abs_integral_tilted_sub_le (ν := M.policyB Z s) hw.1
      (fun a ↦ abs_integral_le_of_bdd hWb) (h.isBdd.section_right s).1
      (fun a ↦ h.abs_apply_le _) hh
    rw [← policyB_add] at h3
    have h4 : F s - ∫ a, M.gradB Z (s, a) * h (s, a) ∂M.policyB Z s
        = (M.gap M.τ (M.policyB (Z + h)) (M.policyB Z) s
          - ∫ a, M.gradB Z (s, a) * h (s, a) ∂M.policyB Z s)
          + M.γ * (∫ a, ∫ s', W s' ∂M.P (s, a) ∂M.policyB (Z + h) s
            - ∫ a, ∫ s', W s' ∂M.P (s, a) ∂M.policyB Z s) := by
      simp only [F]
      rw [M.integral_stateKernel hW]
      simp only [W] at h1 ⊢
      linarith
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hγ', add_mul]
    exact add_le_add h2 ((mul_le_mul_of_nonneg_left h3 hγ').trans_eq (by ring))
  have hmain : (M.valueB (Z + h) - M.valueB Z - M.dvalueB Z h) s
      = 1 / (1 - M.γ) * ∫ s', (F s' - ∫ a, M.gradB Z (s', a) * h (s', a) ∂M.policyB Z s')
          ∂M.occ (M.policyB Z) (Measure.dirac s) := by
    rw [integral_sub (hF.integrable _) (hGb.integrable _), ← hres, mul_sub, ← mul_assoc, one_div,
      inv_mul_cancel₀ hγ.ne', one_mul, ← one_div]
    rfl
  rw [hmain, abs_mul, abs_of_nonneg hinv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd hFb) hinv

end RegMDP

end FisherRaoMDP
