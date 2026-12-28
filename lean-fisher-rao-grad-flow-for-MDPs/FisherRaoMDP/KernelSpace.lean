module

public import FisherRaoMDP.FlowConvergence

/-!
# Kernels with a density with respect to `μ`

A bounded signed kernel `k(da | s) = f(s, a) μ(da)` is represented by its family of densities
`s ↦ f(s, ·) ∈ L¹(μ)`, an element of the Banach space `KerL1 S μ = ℓ^∞(S; L¹(μ))`. The norm is
`sup_s ∫ |f(s, a)| μ(da)`, which is the norm `sup_s ‖k(· | s)‖` of `bM(A | S)` in the paper, see
`RegMDP.norm_kerDens_sub`.

* `toKerL1 μ f`: the kernel with density `f`.
* `RegMDP.kerDens κ`: the element of `KerL1 S μ` given by a policy `κ ≪ μ`.
* `RegMDP.dens Z`: the bounded density of `𝛑(Z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- The Banach space of bounded families `S → L¹(μ)`, with the norm `sup_s ‖p s‖`. -/
abbrev KerL1 (S : Type*) {A : Type*} [MeasurableSpace A] (μ : Measure A) :=
  lp (fun _ : S ↦ Lp ℝ 1 μ) ∞

/-- `f(s, ·)` is integrable for all `s`, and `∫ |f(s, a)| μ(da)` is bounded in `s`. -/
def IsL1 {S : Type*} (μ : Measure A) (f : S × A → ℝ) : Prop :=
  (∀ s, Integrable (fun a ↦ f (s, a)) μ) ∧ ∃ C, ∀ s, ∫ a, |f (s, a)| ∂μ ≤ C

open Classical in
/-- The family `s ↦ f(s, ·)` as an element of `KerL1 S μ`. The value is `0` if `f` does not define
such an element. -/
def toKerL1 {S : Type*} (μ : Measure A) (f : S × A → ℝ) : KerL1 S μ :=
  if h : IsL1 μ f then
    ⟨fun s ↦ (h.1 s).toL1 _, memℓp_infty_iff.2 (by
      obtain ⟨C, hC⟩ := h.2
      refine ⟨C, ?_⟩
      rintro _ ⟨s, rfl⟩
      simpa [L1.norm_of_fun_eq_integral_norm] using hC s)⟩
  else 0

section KerL1

variable {S : Type*} {μ : Measure A} {f g : S × A → ℝ} {C : ℝ}

lemma toKerL1_apply (hf : IsL1 μ f) (s : S) : (toKerL1 μ f : S → Lp ℝ 1 μ) s = (hf.1 s).toL1 _ := by
  rw [toKerL1, dite_eq_left hf]; rfl

lemma toKerL1_ae (hf : IsL1 μ f) (s : S) :
    ((toKerL1 μ f : S → Lp ℝ 1 μ) s : A → ℝ) =ᵐ[μ] fun a ↦ f (s, a) := by
  rw [toKerL1_apply hf]; exact Integrable.coeFn_toL1 _

lemma norm_toKerL1_apply (hf : IsL1 μ f) (s : S) :
    ‖(toKerL1 μ f : S → Lp ℝ 1 μ) s‖ = ∫ a, |f (s, a)| ∂μ := by
  rw [toKerL1_apply hf, L1.norm_of_fun_eq_integral_norm]; rfl

lemma norm_toKerL1_le (hf : IsL1 μ f) (hC0 : 0 ≤ C) (hC : ∀ s, ∫ a, |f (s, a)| ∂μ ≤ C) :
    ‖toKerL1 μ f‖ ≤ C :=
  lp.norm_le_of_forall_le hC0 fun s ↦ (norm_toKerL1_apply hf s).trans_le (hC s)

lemma integral_abs_le_norm (hf : IsL1 μ f) (s : S) : ∫ a, |f (s, a)| ∂μ ≤ ‖toKerL1 μ f‖ :=
  (norm_toKerL1_apply hf s).symm.trans_le (lp.norm_apply_le_norm (by simp) _ s)

lemma IsL1.add (hf : IsL1 μ f) (hg : IsL1 μ g) : IsL1 μ fun x ↦ f x + g x := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨fun s ↦ (hf s).add (hg s), C + D, fun s ↦ ?_⟩
  refine le_trans ?_ (add_le_add (hC s) (hD s))
  rw [← integral_add (hf s).abs (hg s).abs]
  exact integral_mono ((hf s).add (hg s)).abs ((hf s).abs.add (hg s).abs) fun a ↦ abs_add_le _ _

lemma IsL1.const_mul (hf : IsL1 μ f) (r : ℝ) : IsL1 μ fun x ↦ r * f x := by
  obtain ⟨hf, C, hC⟩ := hf
  refine ⟨fun s ↦ (hf s).const_mul r, |r| * C, fun s ↦ ?_⟩
  simp_rw [abs_mul]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg r)

lemma IsL1.sub (hf : IsL1 μ f) (hg : IsL1 μ g) : IsL1 μ fun x ↦ f x - g x := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

lemma toKerL1_add (hf : IsL1 μ f) (hg : IsL1 μ g) :
    toKerL1 μ (fun x ↦ f x + g x) = toKerL1 μ f + toKerL1 μ g := by
  refine lp.ext (funext fun s ↦ ?_)
  rw [FunLike.coe_add, Pi.add_apply, toKerL1_apply (hf.add hg), toKerL1_apply hf, toKerL1_apply hg]
  rfl

lemma toKerL1_const_mul (hf : IsL1 μ f) (r : ℝ) :
    toKerL1 μ (fun x ↦ r * f x) = r • toKerL1 μ f := by
  refine lp.ext (funext fun s ↦ ?_)
  rw [FunLike.coe_smul, Pi.smul_apply, toKerL1_apply (hf.const_mul r), toKerL1_apply hf]
  rfl

lemma toKerL1_sub (hf : IsL1 μ f) (hg : IsL1 μ g) :
    toKerL1 μ (fun x ↦ f x - g x) = toKerL1 μ f - toKerL1 μ g := by
  have := toKerL1_add hf (hg.const_mul (-1))
  rw [toKerL1_const_mul hg, neg_one_smul, ← sub_eq_add_neg] at this
  rw [← this]
  congr 1
  ext x
  ring

lemma IsL1.congr (hf : IsL1 μ f) (h : ∀ s, (fun a ↦ f (s, a)) =ᵐ[μ] fun a ↦ g (s, a)) :
    IsL1 μ g :=
  ⟨fun s ↦ (hf.1 s).congr (h s), hf.2.imp fun _ hC s ↦ (integral_congr_ae (by
    filter_upwards [h s] with a ha
    rw [ha])).symm.trans_le (hC s)⟩

lemma toKerL1_congr (hf : IsL1 μ f) (h : ∀ s, (fun a ↦ f (s, a)) =ᵐ[μ] fun a ↦ g (s, a)) :
    toKerL1 μ f = toKerL1 μ g := by
  refine lp.ext (funext fun s ↦ ?_)
  rw [toKerL1_apply hf, toKerL1_apply (hf.congr h)]
  exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (h s)

lemma ae_eq_of_toKerL1_eq (hf : IsL1 μ f) (hg : IsL1 μ g) (h : toKerL1 μ f = toKerL1 μ g) (s : S) :
    (fun a ↦ f (s, a)) =ᵐ[μ] fun a ↦ g (s, a) :=
  (toKerL1_ae hf s).symm.trans (h ▸ toKerL1_ae hg s)

/-- `p ↦ ∫_B p(s, a) μ(da)` is a continuous linear functional on `KerL1 S μ`. -/
def setIntegralCLM (μ : Measure A) (s : S) (B : Set A) : KerL1 S μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun p := ∫ a in B, ((p : S → Lp ℝ 1 μ) s : A → ℝ) a ∂μ
      map_add' p q := by
        rw [← integral_add (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        rw [FunLike.coe_add, Pi.add_apply]
        exact Lp.coeFn_add _ _
      map_smul' r p := by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        rw [FunLike.coe_smul, Pi.smul_apply]
        exact Lp.coeFn_smul _ _ }
    1 fun p ↦ by
      rw [one_mul]
      refine le_trans ?_ (lp.norm_apply_le_norm (by simp) p s)
      rw [L1.norm_eq_integral_norm]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
        (L1.integrable_coeFn _).norm (.of_forall fun _ ↦ norm_nonneg _))

lemma setIntegralCLM_toKerL1 (hf : IsL1 μ f) (s : S) (B : Set A) :
    setIntegralCLM μ s B (toKerL1 μ f) = ∫ a in B, f (s, a) ∂μ :=
  integral_congr_ae (ae_restrict_of_ae (toKerL1_ae hf s))

end KerL1

lemma IsBdd.mul {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : IsBdd f) (hg : IsBdd g) :
    IsBdd fun x ↦ f x * g x :=
  RegMDP.isBdd_mul (.mk f hf) (.mk g hg)

lemma IsBdd.isL1 {μ : Measure A} [IsProbabilityMeasure μ] {f : S × A → ℝ} (hf : IsBdd f) :
    IsL1 μ f := by
  obtain ⟨hm, C, hC⟩ := id hf
  exact ⟨fun s ↦ (hf.section_right s).integrable μ, C, fun s ↦ le_of_abs_le
    (abs_integral_le_of_bdd fun _ ↦ (abs_abs _).trans_le (hC _))⟩

namespace RegMDP

variable (M : RegMDP S A)

/-! ### Densities of policies -/

/-- The bounded density `exp (Z(s, a)) / ∫ exp (Z(s, a')) μ(da')` of `𝛑(Z)`. -/
def dens (Z : Bb (S × A)) (x : S × A) : ℝ := exp (Z x) / ∫ a, exp (Z (x.1, a)) ∂M.μ

/-- The density `dκ/dμ (a | s)`. -/
def density (κ : Kernel S A) (x : S × A) : ℝ := ((κ x.1).rnDeriv M.μ x.2).toReal

/-- The policy `κ` as an element of `KerL1 S μ`. -/
def kerDens (κ : Kernel S A) : KerL1 S M.μ := toKerL1 M.μ (M.density κ)

variable {M}

lemma integral_exp_pos' (Z : Bb (S × A)) (s : S) : 0 < ∫ a, exp (Z (s, a)) ∂M.μ :=
  integral_exp_pos_of_bdd (Z.isBdd.section_right s).1 fun _ ↦ Z.abs_apply_le _

lemma dens_pos (Z : Bb (S × A)) (x : S × A) : 0 < M.dens Z x :=
  div_pos (Real.exp_pos _) (integral_exp_pos' Z _)

lemma isBdd_dens (Z : Bb (S × A)) : IsBdd (M.dens Z) := by
  have h1 : Measurable fun s ↦ ∫ a, exp (Z (s, a)) ∂M.μ :=
    (StronglyMeasurable.integral_prod_right' (f := fun x : S × A ↦ exp (Z x))
      Z.isBdd.1.exp.stronglyMeasurable).measurable
  refine ⟨Z.isBdd.1.exp.div (h1.comp measurable_fst), exp ‖Z‖ / exp (-‖Z‖), fun x ↦ ?_⟩
  rw [abs_of_pos (dens_pos Z x)]
  have h2 := (integral_exp_mem_Icc (μ := M.μ) (Z.isBdd.section_right x.1).1
    fun a ↦ Z.abs_apply_le _).1
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_of_abs_le (Z.abs_apply_le x)))
    (Real.exp_pos _) h2

/-- Integration against `𝛑(Z)` with the density. -/
lemma integral_policyB (Z : Bb (S × A)) (s : S) (w : A → ℝ) :
    ∫ a, w a ∂M.policyB Z s = ∫ a, w a * M.dens Z (s, a) ∂M.μ := by
  rw [(M.isGibbs_policyB Z).2 s, integral_tilted]
  exact integral_congr_ae (.of_forall fun a ↦ by simp only [smul_eq_mul, dens]; ring)

lemma integral_dens (Z : Bb (S × A)) (s : S) : ∫ a, M.dens Z (s, a) ∂M.μ = 1 := by
  have := integral_policyB (M := M) Z s fun _ ↦ 1
  simpa using this.symm

lemma density_policyB (Z : Bb (S × A)) (s : S) :
    (fun a ↦ M.density (M.policyB Z) (s, a)) =ᵐ[M.μ] fun a ↦ M.dens Z (s, a) := by
  simp only [density, (M.isGibbs_policyB Z).2 s]
  filter_upwards [rnDeriv_tilted_left_self (Z.isBdd.section_right s).1.aemeasurable] with a ha
  rw [ha, ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma isL1_density (Z : Bb (S × A)) : IsL1 M.μ (M.density (M.policyB Z)) :=
  (isBdd_dens Z).isL1.congr fun s ↦ (density_policyB Z s).symm

lemma kerDens_policyB (Z : Bb (S × A)) :
    M.kerDens (M.policyB Z) = toKerL1 M.μ (M.dens Z) :=
  toKerL1_congr (isL1_density Z) (density_policyB Z)

/-- `𝛑(Z)` is determined by its density. -/
lemma policyB_eq_of_ae {Z Z' : Bb (S × A)}
    (h : ∀ s, (fun a ↦ M.dens Z (s, a)) =ᵐ[M.μ] fun a ↦ M.dens Z' (s, a)) :
    M.policyB Z = M.policyB Z' := by
  refine Kernel.ext fun s ↦ ?_
  rw [(M.isGibbs_policyB Z).2 s, (M.isGibbs_policyB Z').2 s, Measure.tilted, Measure.tilted]
  refine withDensity_congr_ae ?_
  filter_upwards [h s] with a ha
  exact congrArg ENNReal.ofReal ha

/-- The norm of `KerL1 S μ` is the one of the paper: for `κ, κ' ∈ Π_μ`, the distance is
`sup_s ‖κ(· | s) - κ'(· | s)‖`, with the total variation norm. -/
lemma norm_kerDens_sub {κ κ' : Kernel S A} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hκ : M.MemPiMu κ) (hκ' : M.MemPiMu κ') :
    ‖M.kerDens κ - M.kerDens κ'‖ = ⨆ s, tvDist (κ s) (κ' s) := by
  obtain ⟨Z, rfl⟩ := M.memPiMu_iff_exists_policyB.1 hκ
  obtain ⟨Z', rfl⟩ := M.memPiMu_iff_exists_policyB.1 hκ'
  have hZ := isBdd_dens (M := M) Z
  have hZ' := isBdd_dens (M := M) Z'
  rw [kerDens_policyB, kerDens_policyB, ← toKerL1_sub hZ.isL1 hZ'.isL1, lp.norm_eq_ciSup]
  refine iSup_congr fun s ↦ ?_
  rw [norm_toKerL1_apply (hZ.sub hZ').isL1]
  have hr : Measurable fun a ↦ ENNReal.ofReal (M.dens Z (s, a) / M.dens Z' (s, a)) :=
    ((hZ.section_right s).1.div (hZ'.section_right s).1).ennreal_ofReal
  -- `d𝛑(Z)/d𝛑(Z') = dens Z / dens Z'`
  have hd : M.policyB Z s = (M.policyB Z' s).withDensity
      fun a ↦ ENNReal.ofReal (M.dens Z (s, a) / M.dens Z' (s, a)) := by
    have hm' := (hZ'.section_right s).1
    have e : ∀ Z : Bb (S × A), M.policyB Z s
        = M.μ.withDensity fun a ↦ ENNReal.ofReal (M.dens Z (s, a)) := fun Z ↦
      (M.isGibbs_policyB Z).2 s
    rw [e Z, e Z', ← withDensity_mul _ hm'.ennreal_ofReal hr]
    congr 1
    ext a
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (dens_pos Z' _).le, mul_div_cancel₀ _ (dens_pos Z' _).ne']
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac (hd ▸ withDensity_absolutelyContinuous _ _), hd]
  have h1 : ∫ a, |1 - (((M.policyB Z' s).withDensity fun a ↦
        ENNReal.ofReal (M.dens Z (s, a) / M.dens Z' (s, a))).rnDeriv (M.policyB Z' s) a).toReal|
        ∂M.policyB Z' s
      = ∫ a, |1 - M.dens Z (s, a) / M.dens Z' (s, a)| ∂M.policyB Z' s := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity (M.policyB Z' s) hr] with a ha
    rw [ha, ENNReal.toReal_ofReal (div_nonneg (dens_pos Z _).le (dens_pos Z' _).le)]
  rw [h1, integral_policyB]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  have hp := dens_pos (M := M) Z' (s, a)
  simp only
  nth_rw 3 [← abs_of_pos hp]
  rw [← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne', abs_sub_comm]

end RegMDP

end FisherRaoMDP
