module

public import FisherRaoMDP.KernelSpace

/-!
# The Fisher–Rao flow: definition and existence

* `RegMDP.IsFRFlow`: solutions of the Fisher–Rao flow (2.9) in `C¹(I; Π_μ)`.
* `RegMDP.IsMDFlow.isFRFlow`: Lemma 2.4 (1) of the paper. If `Z` solves the mirror descent flow, then
  `π_t = 𝛑(Z_t)` solves the Fisher–Rao flow.
* `RegMDP.exists_lipschitz_frField`: the field of the Fisher–Rao flow is Lipschitz with respect to
  the norm `sup_s ‖·‖` on policies whose log-densities are bounded by a fixed constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- First order expansion of the density of `ν.tilted h`, uniform in `ν`. -/
lemma abs_exp_div_sub_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {h : α → ℝ} {δ : ℝ} (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) (x : α) :
    |exp (h x) / ∫ x, exp (h x) ∂ν - 1 - (h x - ∫ x, h x ∂ν)| ≤ 18 * δ ^ 2 := by
  obtain ⟨h3, r2⟩ := integral_exp_expansion (ν := ν) hh hδ hδ1
  have r1 := abs_exp_sub_le_sq (hδ x) hδ1
  have bH : |∫ x, h x ∂ν| ≤ δ := abs_integral_le_of_bdd hδ
  have bh := hδ x
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans bh
  set N := ∫ x, exp (h x) ∂ν
  set H := ∫ x, h x ∂ν
  have hN0 : 0 < N := by linarith
  have id : exp (h x) / N - 1 - (h x - H)
      = ((exp (h x) - 1 - h x) - H * (h x - H) - (N - 1 - H) * (1 + h x - H)) / N := by
    field_simp; ring
  have b1 : |h x - H| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
  have b2 : |1 + h x - H| ≤ 3 := by
    rw [abs_le] at b1 ⊢; constructor <;> linarith [b1.1, b1.2]
  have t1 : |H * (h x - H)| ≤ δ * (2 * δ) := by
    rw [abs_mul]; exact mul_le_mul bH b1 (abs_nonneg _) hδ0
  have t2 : |(N - 1 - H) * (1 + h x - H)| ≤ δ ^ 2 * 3 := by
    rw [abs_mul]; exact mul_le_mul r2 b2 (abs_nonneg _) (sq_nonneg _)
  rw [id, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  have := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add r1 t1)) t2)
  nlinarith [sq_nonneg δ]

namespace RegMDP

variable (M : RegMDP S A)

/-! ### Definition -/

/-- The right-hand side `-(Q^κ_τ + τ ln (dκ/dμ) - V^κ_τ) κ(da | s)` of the Fisher–Rao flow (2.9), as
an element of `KerL1 S μ`. -/
def frField (κ : Kernel S A) [IsMarkovKernel κ] : KerL1 S M.μ :=
  toKerL1 M.μ fun x ↦ -M.flatDeriv κ x * M.density κ x

/-- `(π_t) = κ` is a solution of the Fisher–Rao flow (2.9) in `C¹(I; Π_μ)`, that is,
`π_t ∈ Π_μ` for all `t ∈ I`, and `t ↦ π_t` is continuously differentiable on `I` with
`∂_t π_t(da | s) = -(Q^{π_t}_τ + τ ln (dπ_t/dμ) - V^{π_t}_τ)(s, a) π_t(da | s)`,
where the derivative is taken with respect to the norm `sup_s ‖k(· | s)‖`, and is one-sided at the
end points of `I`. -/
structure IsFRFlow (I : Set ℝ) (κ : ℝ → Kernel S A) [∀ t, IsMarkovKernel (κ t)] : Prop where
  memPiMu : ∀ t ∈ I, M.MemPiMu (κ t)
  hasDerivWithinAt : ∀ t ∈ I, HasDerivWithinAt (fun r ↦ M.kerDens (κ r)) (M.frField (κ t)) I t
  continuousOn : ContinuousOn (fun t ↦ M.frField (κ t)) I

variable {M}

lemma isL1_gradB (Z : Bb (S × A)) : IsL1 M.μ fun x ↦ -M.gradB Z x * M.dens Z x := by
  refine (IsBdd.mul (f := fun x ↦ -M.gradB Z x) ?_ (isBdd_dens Z)).isL1
  simpa using (M.gradB Z).isBdd.const_mul (-1)

lemma frField_policyB (Z : Bb (S × A)) :
    M.frField (M.policyB Z) = toKerL1 M.μ fun x ↦ -M.gradB Z x * M.dens Z x := by
  refine (toKerL1_congr (isL1_gradB Z) fun s ↦ ?_).symm
  filter_upwards [flatDeriv_ae (M.isGibbs_policyB Z) s, density_policyB Z s] with a h1 h2
  rw [h1, h2]
  rfl

lemma frField_congr {κ κ' : Kernel S A} [IsMarkovKernel κ] [IsMarkovKernel κ'] (h : κ = κ') :
    M.frField κ = M.frField κ' := by
  subst h; rfl

lemma V_congr {κ κ' : Kernel S A} [IsMarkovKernel κ] [IsMarkovKernel κ'] (h : κ = κ') :
    M.V κ = M.V κ' := by
  subst h; rfl

/-- `κ ∈ Π_μ` is determined by its density. -/
lemma eq_of_kerDens_eq {κ κ' : Kernel S A} (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ')
    (h : M.kerDens κ = M.kerDens κ') : κ = κ' := by
  obtain ⟨Z, rfl⟩ := M.memPiMu_iff_exists_policyB.1 hκ
  obtain ⟨Z', rfl⟩ := M.memPiMu_iff_exists_policyB.1 hκ'
  rw [kerDens_policyB, kerDens_policyB] at h
  exact policyB_eq_of_ae (ae_eq_of_toKerL1_eq (isBdd_dens Z).isL1 (isBdd_dens Z').isL1 h)

/-! ### Differentiability of the policy -/

lemma integral_abs_dens_mul_le (Z : Bb (S × A)) {u : S × A → ℝ} {C : ℝ} (hu : ∀ x, |u x| ≤ C)
    (s : S) : ∫ a, |M.dens Z (s, a) * u (s, a)| ∂M.μ ≤ C := by
  have : ∫ a, |M.dens Z (s, a) * u (s, a)| ∂M.μ = ∫ a, |u (s, a)| ∂M.policyB Z s := by
    rw [integral_policyB]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    simp only
    rw [abs_mul, abs_of_pos (dens_pos Z _), mul_comm]
  rw [this]
  exact le_of_abs_le (abs_integral_le_of_bdd fun a ↦ (abs_abs _).trans_le (hu _))

lemma integral_exp_policyB (Z h : Bb (S × A)) (s : S) : ∫ a, exp (h (s, a)) ∂M.policyB Z s
    = (∫ a, exp ((Z + h) (s, a)) ∂M.μ) / ∫ a, exp (Z (s, a)) ∂M.μ := by
  rw [integral_policyB, ← integral_div]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only [dens, Bb.add_apply, Real.exp_add]; ring

lemma dens_add (Z h : Bb (S × A)) (x : S × A) : M.dens (Z + h) x
    = M.dens Z x * (exp (h x) / ∫ a, exp (h (x.1, a)) ∂M.policyB Z x.1) := by
  have h2 := (integral_exp_pos' (M := M) Z x.1).ne'
  have h3 := (integral_exp_pos' (M := M) (Z + h) x.1).ne'
  rw [integral_exp_policyB, dens, dens, Bb.add_apply, Real.exp_add]
  field_simp

lemma isBdd_sub_integral (Z h : Bb (S × A)) :
    IsBdd fun x : S × A ↦ h x - ∫ a, h (x.1, a) ∂M.policyB Z x.1 :=
  h.isBdd.sub ((h.isBdd.integral_kernel (M.policyB Z)).comp measurable_fst)

/-- The derivative of `Z ↦ 𝛑(Z)` at `Z`:
`h ↦ (h(s, a) - ∫ h(s, a') 𝛑(Z)(da' | s)) 𝛑(Z)(da | s)`. -/
def dkerDens (M : RegMDP S A) (Z : Bb (S × A)) : Bb (S × A) →L[ℝ] KerL1 S M.μ :=
  LinearMap.mkContinuous
    { toFun h := toKerL1 M.μ fun x ↦ M.dens Z x * (h x - ∫ a, h (x.1, a) ∂M.policyB Z x.1)
      map_add' h k := by
        rw [← toKerL1_add ((isBdd_dens Z).mul (isBdd_sub_integral Z h)).isL1
          ((isBdd_dens Z).mul (isBdd_sub_integral Z k)).isL1]
        congr 1
        ext x
        simp only [Bb.add_apply]
        rw [integral_add ((h.isBdd.section_right _).integrable _)
          ((k.isBdd.section_right _).integrable _)]
        ring
      map_smul' r h := by
        rw [RingHom.id_apply,
          ← toKerL1_const_mul ((isBdd_dens Z).mul (isBdd_sub_integral Z h)).isL1]
        congr 1
        ext x
        simp only [Bb.smul_apply]
        rw [integral_const_mul]
        ring }
    2 fun h ↦ norm_toKerL1_le ((isBdd_dens Z).mul (isBdd_sub_integral Z h)).isL1 (by positivity)
      (integral_abs_dens_mul_le Z (u := fun x ↦ h x - ∫ a, h (x.1, a) ∂M.policyB Z x.1) fun x ↦
        (abs_sub _ _).trans (by
        have h1 := h.abs_apply_le x
        have h2 := abs_integral_le_of_bdd (μ := M.policyB Z x.1) (g := fun a ↦ h (x.1, a))
          fun a ↦ h.abs_apply_le _
        linarith))

lemma dkerDens_apply (Z h : Bb (S × A)) : M.dkerDens Z h
    = toKerL1 M.μ fun x ↦ M.dens Z x * (h x - ∫ a, h (x.1, a) ∂M.policyB Z x.1) := rfl

/-- `Z ↦ 𝛑(Z)` is Fréchet differentiable. Compare Proposition 3.6 of the paper. -/
theorem hasFDerivAt_kerDens (Z : Bb (S × A)) :
    HasFDerivAt (fun Z ↦ M.kerDens (M.policyB Z)) (M.dkerDens Z) Z := by
  refine hasFDerivAt_of_sq (C := 18) fun h hh ↦ ?_
  have b := fun Z ↦ isBdd_dens (M := M) Z
  have bd := (b Z).mul (isBdd_sub_integral (M := M) Z h)
  rw [kerDens_policyB, kerDens_policyB, dkerDens_apply, ← toKerL1_sub (b _).isL1 (b _).isL1,
    ← toKerL1_sub ((b _).sub (b _)).isL1 bd.isL1]
  refine norm_toKerL1_le (((b _).sub (b _)).sub bd).isL1 (by positivity) fun s ↦ ?_
  have := integral_abs_dens_mul_le (M := M) Z (u := fun x ↦
    exp (h x) / ∫ a, exp (h (x.1, a)) ∂M.policyB Z x.1 - 1
      - (h x - ∫ a, h (x.1, a) ∂M.policyB Z x.1)) (fun x ↦
    abs_exp_div_sub_le (ν := M.policyB Z x.1) (h.isBdd.section_right x.1).1
      (fun a ↦ h.abs_apply_le _) hh x.2) s
  refine (integral_congr_ae (.of_forall fun a ↦ ?_)).trans_le this
  simp only
  rw [dens_add]
  congr 1
  ring

lemma dkerDens_mdField (Z : Bb (S × A)) :
    M.dkerDens Z (M.mdField Z) = M.frField (M.policyB Z) := by
  rw [dkerDens_apply, frField_policyB]
  congr 1
  ext x
  have ig : Integrable (fun a ↦ -M.gradB Z (x.1, a)) (M.policyB Z x.1) :=
    (((M.gradB Z).isBdd.section_right x.1).integrable _).neg
  simp only [mdField_eq]
  rw [integral_sub ig (integrable_const _), integral_neg, M.integral_gradB_self]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-! ### Normalised log-densities -/

/-- `∫ exp (Z(s, a)) μ(da) = 1` for all `s`, that is, `Z = ln (d𝛑(Z)/dμ)`. -/
def Normalised (M : RegMDP S A) (Z : Bb (S × A)) : Prop := ∀ s, ∫ a, exp (Z (s, a)) ∂M.μ = 1

/-- The log-density `Z - ln ∫ exp Z dμ` of `𝛑(Z)`. -/
def normalise (M : RegMDP S A) (Z : Bb (S × A)) : Bb (S × A) :=
  .mk (fun x ↦ Z x - log (∫ a, exp (Z (x.1, a)) ∂M.μ))
    (Z.isBdd.sub ((Z.isBdd.log_integral_exp M.μ).comp measurable_fst))

lemma exp_normalise (Z : Bb (S × A)) (x : S × A) : exp (M.normalise Z x) = M.dens Z x := by
  change exp (Z x - log _) = _
  rw [Real.exp_sub, Real.exp_log (integral_exp_pos' Z _), dens]

lemma normalised_normalise (Z : Bb (S × A)) : M.Normalised (M.normalise Z) := fun s ↦ by
  simp_rw [exp_normalise]; exact integral_dens Z s

lemma Normalised.dens_eq {Z : Bb (S × A)} (hZ : M.Normalised Z) (x : S × A) :
    M.dens Z x = exp (Z x) := by rw [dens, hZ, div_one]

lemma policyB_normalise (Z : Bb (S × A)) : M.policyB (M.normalise Z) = M.policyB Z :=
  policyB_eq_of_ae fun _ ↦ .of_forall fun _ ↦ by
    simp only [(normalised_normalise Z).dens_eq, exp_normalise]

lemma norm_normalise_le (Z : Bb (S × A)) : ‖M.normalise Z‖ ≤ 2 * ‖Z‖ :=
  Bb.norm_le (by positivity) fun x ↦ (abs_sub _ _).trans (by
    have h1 := Z.abs_apply_le x
    have h2 := abs_log_integral_exp_le (μ := M.μ) (Z.isBdd.section_right x.1).1
      fun a ↦ Z.abs_apply_le _
    linarith)

lemma Normalised.gradB_eq {Z : Bb (S × A)} (hZ : M.Normalised Z) (x : S × A) :
    M.gradB Z x = M.Q (M.valueB Z) x + M.τ * Z x - M.valueB Z x.1 := by
  rw [gradB_apply, hZ, Real.log_one, sub_zero]

/-! ### Lipschitz continuity of the field -/

lemma abs_sub_le_exp_mul {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |a - b| ≤ exp L * |exp a - exp b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm a, abs_sub_comm (exp a)]; exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h))]
  have h1 : exp b * (a - b) ≤ exp a - exp b := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
    rw [← Real.exp_add] at this
    simp only [add_sub_cancel] at this
    linarith
  have h2 : 1 ≤ exp L * exp b := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [(abs_le.1 hb).1])
  calc a - b ≤ exp L * exp b * (a - b) := le_mul_of_one_le_left (sub_nonneg.2 h) h2
    _ = exp L * (exp b * (a - b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos L).le

section Lipschitz

variable {Z Z' : Bb (S × A)} {L G : ℝ}

lemma integral_abs_dens_sub_le (Z Z' : Bb (S × A)) (s : S) :
    ∫ a, |M.dens Z (s, a) - M.dens Z' (s, a)| ∂M.μ
      ≤ ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := by
  have h := isBdd_dens (M := M) Z
  have h' := isBdd_dens (M := M) Z'
  rw [kerDens_policyB, kerDens_policyB, ← toKerL1_sub h.isL1 h'.isL1]
  exact integral_abs_le_norm (h.sub h').isL1 s

/-- `|∫ w d𝛑(Z) - ∫ w d𝛑(Z')| ≤ ‖w‖ ‖𝛑(Z) - 𝛑(Z')‖`. -/
lemma abs_integral_policyB_sub_le {w : A → ℝ} (hw : IsBdd w) (hG : ∀ a, |w a| ≤ G) (s : S) :
    |∫ a, w a ∂M.policyB Z s - ∫ a, w a ∂M.policyB Z' s|
      ≤ G * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := by
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure M.μ
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG a₀)
  have h := (isBdd_dens (M := M) Z).section_right s
  have h' := (isBdd_dens (M := M) Z').section_right s
  rw [integral_policyB, integral_policyB, ← integral_sub ((hw.mul h).integrable _)
    ((hw.mul h').integrable _)]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (integral_abs_dens_sub_le Z Z' s) hG0))
  rw [← integral_const_mul]
  refine integral_mono (((hw.mul h).sub (hw.mul h')).integrable _).abs
    (((h.sub h').integrable _).abs.const_mul G) fun a ↦ ?_
  simp only
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hG a) (abs_nonneg _)

/-- The value function is Lipschitz with respect to the norm of `KerL1 S μ`, on policies with
bounded log-densities. -/
lemma abs_V_sub_le_kerDens (hL : ‖Z‖ ≤ L) (hL' : ‖Z'‖ ≤ L) (hG : ‖M.gradB Z'‖ ≤ G) (s : S) :
    |M.V (M.policyB Z) s - M.V (M.policyB Z') s| ≤ 1 / (1 - M.γ) * ((G + M.τ * (2 * L))
      * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖) := by
  have hZ := M.memPiMu_policyB Z
  have hZ' := M.memPiMu_policyB Z'
  set d := ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖
  have h1 := integral_gap hZ hZ' (Measure.dirac s)
  rw [integral_dirac' _ _ (isBdd_V hZ).1.stronglyMeasurable,
    integral_dirac' _ _ (isBdd_V hZ').1.stronglyMeasurable] at h1
  have h2 : ∀ s, |M.gap M.τ (M.policyB Z) (M.policyB Z') s| ≤ (G + M.τ * (2 * L)) * d := fun s ↦ by
    have h3 := abs_integral_policyB_sub_le (M := M) (Z := Z) (Z' := Z')
      ((M.gradB Z').isBdd.section_right s) (fun a ↦ ((M.gradB Z').abs_apply_le _).trans hG) s
    rw [M.integral_gradB_self, sub_zero, M.integral_gradB _ hZ] at h3
    have hh := (Z - Z').isBdd.section_right s
    have hhb : ∀ a, |(Z - Z') (s, a)| ≤ 2 * L := fun a ↦
      ((Z - Z').abs_apply_le _).trans ((norm_sub_le _ _).trans (by linarith))
    have e : M.policyB Z s = (M.policyB Z' s).tilted fun a ↦ (Z - Z') (s, a) := by
      rw [← policyB_add, add_sub_cancel]
    have h4 : (klDiv (M.policyB Z s) (M.policyB Z' s)).toReal ≤ 2 * L * d := by
      have h5 := abs_integral_policyB_sub_le (M := M) (Z := Z) (Z' := Z') hh hhb s
      have h6 := integral_le_log_integral_exp (ν := M.policyB Z' s) hh.1 hhb
      have h7 : (klDiv (M.policyB Z s) (M.policyB Z' s)).toReal
          = ∫ a, (Z - Z') (s, a) ∂M.policyB Z s
            - log (∫ a, exp ((Z - Z') (s, a)) ∂M.policyB Z' s) := by
        rw [e, toReal_klDiv_tilted hh.1 hhb, integral_llr_tilted hh.1 hhb]
      rw [h7]
      linarith [le_of_abs_le h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos M.τ_pos, abs_of_nonneg ENNReal.toReal_nonneg, add_mul, mul_assoc M.τ]
    exact add_le_add h3 (mul_le_mul_of_nonneg_left h4 M.τ_pos.le)
  have h6 := abs_integral_le_of_bdd (μ := M.occ (M.policyB Z) (Measure.dirac s)) h2
  rw [h1, abs_mul, abs_of_pos M.one_sub_γ_pos] at h6
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ M.one_sub_γ_pos]
  linarith

/-- The field of the Fisher–Rao flow is Lipschitz with respect to the norm of `KerL1 S μ` on the set
of policies whose log-densities are bounded by a fixed constant. -/
lemma exists_lipschitz_frField (M : RegMDP S A) (L : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ Z Z' : Bb (S × A), M.Normalised Z → M.Normalised Z' → ‖Z‖ ≤ L → ‖Z'‖ ≤ L →
      ‖M.frField (M.policyB Z) - M.frField (M.policyB Z')‖
        ≤ K * ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ := by
  rcases lt_or_ge L 0 with hL0 | hL0
  · exact ⟨0, le_rfl, fun Z _ _ _ h ↦ absurd ((norm_nonneg Z).trans h) (not_le.2 hL0)⟩
  have hτ := M.τ_pos
  have hγ := M.one_sub_γ_pos
  set G := 2 * (1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * L)) with hGdef
  have hG0 : 0 ≤ G := by have := one_div_nonneg.2 hγ.le; positivity
  set D := 1 / (1 - M.γ) * (G + M.τ * (2 * L)) with hD
  have hD0 : 0 ≤ D := by have := one_div_nonneg.2 hγ.le; positivity
  refine ⟨2 * D + (M.τ * exp L * exp L + G), by positivity, fun Z Z' hN hN' hZ hZ' ↦ ?_⟩
  set d := ‖M.kerDens (M.policyB Z) - M.kerDens (M.policyB Z')‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hG : ‖M.gradB Z'‖ ≤ G := (norm_gradB_le Z').trans (by rw [hGdef]; gcongr)
  have hV : ∀ s, |M.valueB Z s - M.valueB Z' s| ≤ D * d := fun s ↦
    (abs_V_sub_le_kerDens hZ hZ' hG s).trans_eq (by rw [hD]; ring)
  have hQ : ∀ x, |M.Q (M.valueB Z) x - M.Q (M.valueB Z') x| ≤ D * d := fun x ↦
    (abs_Q_sub_le (M.valueB Z).isBdd (M.valueB Z').isBdd hV x).trans
      (mul_le_of_le_one_left (by positivity) M.γ_lt_one.le)
  have b := isBdd_dens (M := M) Z
  have b' := isBdd_dens (M := M) Z'
  rw [frField_policyB, frField_policyB, ← toKerL1_sub (isL1_gradB Z) (isL1_gradB Z')]
  refine norm_toKerL1_le ((isL1_gradB Z).sub (isL1_gradB Z')) (by positivity) fun s ↦ ?_
  -- pointwise estimate of `g p - g' p'`, with `g` the flat derivative and `p` the density
  have key : ∀ a, |-M.gradB Z (s, a) * M.dens Z (s, a) - -M.gradB Z' (s, a) * M.dens Z' (s, a)|
      ≤ 2 * (D * d) * M.dens Z (s, a)
        + (M.τ * exp L * exp L + G) * |M.dens Z (s, a) - M.dens Z' (s, a)| := fun a ↦ by
    have hp := dens_pos (M := M) Z (s, a)
    have hpL : M.dens Z (s, a) ≤ exp L := by
      rw [hN.dens_eq]; exact Real.exp_le_exp.2 ((le_of_abs_le (Z.abs_apply_le _)).trans hZ)
    have h1 : |Z (s, a) - Z' (s, a)| ≤ exp L * |M.dens Z (s, a) - M.dens Z' (s, a)| := by
      rw [hN.dens_eq, hN'.dens_eq]
      exact abs_sub_le_exp_mul ((Z.abs_apply_le _).trans hZ) ((Z'.abs_apply_le _).trans hZ')
    have h2 : |M.gradB Z (s, a) - M.gradB Z' (s, a)|
        ≤ 2 * (D * d) + M.τ * (exp L * |M.dens Z (s, a) - M.dens Z' (s, a)|) := by
      have e : M.gradB Z (s, a) - M.gradB Z' (s, a)
          = (M.Q (M.valueB Z) (s, a) - M.Q (M.valueB Z') (s, a))
            - (M.valueB Z s - M.valueB Z' s) + M.τ * (Z (s, a) - Z' (s, a)) := by
        rw [hN.gradB_eq, hN'.gradB_eq]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (by linarith [hQ (s, a), hV s])) ?_)
      rw [abs_mul, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left h1 hτ.le
    have e : -M.gradB Z (s, a) * M.dens Z (s, a) - -M.gradB Z' (s, a) * M.dens Z' (s, a)
        = -((M.gradB Z (s, a) - M.gradB Z' (s, a)) * M.dens Z (s, a)
          + M.gradB Z' (s, a) * (M.dens Z (s, a) - M.dens Z' (s, a))) := by ring
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hp]
    have h3 := mul_le_mul_of_nonneg_right h2 hp.le
    have h4 := mul_le_mul_of_nonneg_right (((M.gradB Z').abs_apply_le (s, a)).trans hG)
      (abs_nonneg (M.dens Z (s, a) - M.dens Z' (s, a)))
    have h5 := mul_le_mul_of_nonneg_left hpL (by positivity :
      0 ≤ M.τ * (exp L * |M.dens Z (s, a) - M.dens Z' (s, a)|))
    linarith
  have i1 := (b.section_right s).integrable M.μ
  have i2 := (((b.sub b').section_right s).integrable M.μ).abs
  refine (integral_mono (((isL1_gradB Z).sub (isL1_gradB Z')).1 s).abs
    ((i1.const_mul _).add (i2.const_mul _)) key).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_dens, mul_one]
  have h6 := mul_le_mul_of_nonneg_left (integral_abs_dens_sub_le (M := M) Z Z' s)
    (by positivity : 0 ≤ M.τ * exp L * exp L + G)
  linarith

end Lipschitz

/-! ### Existence -/

/-- **Lemma 2.4 (1).** If `Z` solves the mirror descent flow (2.10) on `I`, then `π_t = 𝛑(Z_t)`
solves the Fisher–Rao flow (2.9) in `C¹(I; Π_μ)`. -/
theorem IsMDFlow.isFRFlow {I : Set ℝ} {Z : ℝ → Bb (S × A)} (hZ : M.IsMDFlow I Z) :
    M.IsFRFlow I fun t ↦ M.policyB (Z t) := by
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun r ↦ M.kerDens (M.policyB (Z r)))
      (M.frField (M.policyB (Z t))) I t := fun t ht ↦ by
    rw [← dkerDens_mdField]
    exact (hasFDerivAt_kerDens (Z t)).comp_hasDerivWithinAt t (hZ t ht)
  refine ⟨fun t _ ↦ M.memPiMu_policyB _, hd, fun t ht ↦ ?_⟩
  obtain ⟨K, -, hK⟩ := exists_lipschitz_frField M (2 * (‖Z t‖ + 1))
  have hc := (hd t ht).continuousWithinAt
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Filter.Tendsto (fun r ↦ K * ‖M.kerDens (M.policyB (Z r))
      - M.kerDens (M.policyB (Z t))‖) (𝓝[I] t) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hc).const_mul K
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  have h2 : ∀ᶠ r in 𝓝[I] t, ‖Z r‖ < ‖Z t‖ + 1 :=
    ((hZ t ht).continuousWithinAt.norm).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h2] with r hr
  have h3 := hK (M.normalise (Z r)) (M.normalise (Z t)) (normalised_normalise _)
    (normalised_normalise _) ((norm_normalise_le _).trans (by linarith))
    ((norm_normalise_le _).trans (by linarith))
  rwa [frField_congr (policyB_normalise (Z r)), frField_congr (policyB_normalise (Z t)),
    policyB_normalise, policyB_normalise] at h3

end RegMDP

end FisherRaoMDP
