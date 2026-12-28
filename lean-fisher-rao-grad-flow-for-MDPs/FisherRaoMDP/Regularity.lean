module

public import FisherRaoMDP.FisherRaoUniqueness
public import FisherRaoMDP.OccupancyLipschitz

/-!
# Regularity of the value function and of the log-density

* `RegMDP.log_density_V_Q_bounds`: Proposition 3.1 of the paper (bounds for `ln (dπ/dμ)`, `V^π_τ`
  and `Q^π_τ`).
* `RegMDP.abs_Q_sub_le_of_policy`: Proposition 3.3 of the paper (continuity of `π ↦ Q^π_τ`).
* `RegMDP.hasFDerivAt_normalise`: Proposition 3.7 of the paper (differentiability of the
  log-density `f ↦ ln (d𝛑(f)/dμ)`).
* `RegMDP.hasFDerivAt_integral_logPartition`: Proposition 3.9 of the paper (differentiability of
  `f ↦ ∫ ln ∫ exp (f(s, a)) μ(da) ν(ds)`).
* `RegMDP.bregman_eq_integral_klDiv`: Lemma 4.3 of the paper (the Bregman divergence `D_ν` and the
  KL divergence).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP.RegMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {M : RegMDP S A}

/-! ### Bounds and continuity -/

/-- `ln (d𝛑(f)/dμ) = f - ln ∫ exp f dμ`. -/
lemma llr_policyB_ae_normalise (f : Bb (S × A)) (s : S) :
    llr (M.policyB f s) M.μ =ᵐ[M.μ] fun a ↦ M.normalise f (s, a) := by
  have h := llr_policyB_ae (M := M) (normalised_normalise f) s
  rwa [policyB_normalise] at h

/-- **Proposition 3.1**. Let `f ∈ B_b(S × A)` and `π = 𝛑(f)`. Then `‖ln (dπ/dμ)‖ ≤ 2 ‖f‖`,
`‖V^π_τ‖ ≤ (1 - γ)⁻¹ (‖c‖ + 2 τ ‖f‖)` and `‖Q^π_τ‖ ≤ (1 - γ)⁻¹ (‖c‖ + 2 τ γ ‖f‖)`. -/
theorem log_density_V_Q_bounds (f : Bb (S × A)) :
    (∀ s, ∀ᵐ a ∂M.μ, |llr (M.policyB f s) M.μ a| ≤ 2 * ‖f‖) ∧
      (∀ s, |M.V (M.policyB f) s| ≤ 1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * ‖f‖)) ∧
      ∀ x, |M.Q (M.V (M.policyB f)) x| ≤ 1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * M.γ * ‖f‖) := by
  have hγ := M.one_sub_γ_pos
  have hV := norm_valueB_le (M := M) f
  refine ⟨fun s ↦ ?_, fun s ↦ ((M.valueB f).abs_apply_le s).trans hV, fun x ↦ ?_⟩
  · filter_upwards [llr_policyB_ae_normalise f s] with a ha
    rw [ha]
    exact ((M.normalise f).abs_apply_le _).trans (norm_normalise_le f)
  · refine (abs_Q_le (M.valueB f) x).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left hV M.γ_nonneg) _).trans_eq ?_)
    field_simp
    ring

/-- **Proposition 3.3**. Let `f ∈ B_b(S × A)`, `π = 𝛑(f)` and `π' = κ' ∈ Π_μ`. If
`‖ln (dπ'/dπ)‖ ≤ C`, then
`‖Q^{π'}_τ - Q^π_τ‖ ≤ γ / (1 - γ)² (‖c‖ + 2 τ ‖f‖) ‖π - π'‖ + τ γ / (1 - γ) C`. -/
theorem abs_Q_sub_le_of_policy (f : Bb (S × A)) {κ' : Kernel S A} [IsMarkovKernel κ']
    (hκ' : M.MemPiMu κ') {C : ℝ} (hC : ∀ s, ∀ᵐ a ∂M.μ, |llr (κ' s) (M.policyB f s) a| ≤ C)
    (x : S × A) :
    |M.Q (M.V κ') x - M.Q (M.V (M.policyB f)) x|
      ≤ M.γ / (1 - M.γ) ^ 2 * (‖M.cB‖ + 2 * M.τ * ‖f‖)
          * ‖M.kerDens (M.policyB f) - M.kerDens κ'‖ + M.τ * M.γ / (1 - M.γ) * C := by
  have hγ := M.one_sub_γ_pos
  have hτ := M.τ_pos
  have hf := M.memPiMu_policyB f
  set R := 1 / (1 - M.γ) * (‖M.cB‖ + 2 * M.τ * ‖f‖) with hR
  set d := ‖M.kerDens (M.policyB f) - M.kerDens κ'‖ with hd
  -- the flat derivative without the term `V^π_τ(s)`, which does not contribute
  let w : S × A → ℝ := fun x ↦ M.Q (M.V (M.policyB f)) x + M.τ * M.normalise f x
  have hw : IsBdd w := (isBdd_Q (isBdd_V hf)).add ((M.normalise f).isBdd.const_mul _)
  have hwR : ∀ x, |w x| ≤ R := fun x ↦ by
    have h1 := (log_density_V_Q_bounds (M := M) f).2.2 x
    have h2 := mul_le_mul_of_nonneg_left
      (((M.normalise f).abs_apply_le x).trans (norm_normalise_le f)) hτ.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hτ]
    refine (add_le_add h1 h2).trans_eq ?_
    rw [hR]
    field_simp
    ring
  have hgap : ∀ s, |M.gap M.τ κ' (M.policyB f) s| ≤ R * d + M.τ * C := fun s ↦ by
    have h1 : ∫ a, M.flatDeriv (M.policyB f) (s, a) ∂κ' s
        = ∫ a, w (s, a) ∂κ' s - ∫ a, w (s, a) ∂M.policyB f s := by
      have h2 : ∀ (m : Measure A) [IsProbabilityMeasure m], ∫ a, M.gradB f (s, a) ∂m
          = ∫ a, w (s, a) ∂m - M.V (M.policyB f) s := fun m _ ↦ by
        have : ∀ a, M.gradB f (s, a) = w (s, a) - M.V (M.policyB f) s := fun a ↦ rfl
        simp_rw [this]
        rw [integral_sub ((hw.section_right s).integrable _) (integrable_const _)]
        simp
      have h3 := M.integral_gradB_self f s
      rw [h2] at h3
      rw [← M.integral_gradB f hκ', h2]
      linarith
    have h4 : |∫ a, w (s, a) ∂κ' s - ∫ a, w (s, a) ∂M.policyB f s| ≤ R * d := by
      obtain ⟨Z', rfl⟩ := M.memPiMu_iff_exists_policyB.1 hκ'
      rw [hd, norm_sub_rev]
      exact abs_integral_policyB_sub_le (hw.section_right s) (fun a ↦ hwR _) s
    have h5 : (klDiv (κ' s) (M.policyB f s)).toReal ≤ C := by
      obtain ⟨g, hg⟩ := id hκ'
      rw [toReal_klDiv_of_measure_eq (ac_policyB hκ' f s) (by simp)]
      have h6 : ∀ᵐ a ∂κ' s, ‖llr (κ' s) (M.policyB f s) a‖ ≤ C :=
        (hg.absolutelyContinuous s).ae_le (hC s)
      exact (le_abs_self _).trans (by simpa using norm_integral_le_of_norm_le_const h6)
    rw [gap, h1]
    refine (abs_add_le _ _).trans (add_le_add h4 ?_)
    rw [abs_mul, abs_of_pos hτ, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left h5 hτ.le
  have hV : ∀ s, |M.V κ' s - M.V (M.policyB f) s| ≤ 1 / (1 - M.γ) * (R * d + M.τ * C) := fun s ↦ by
    have h1 := integral_gap hκ' hf (Measure.dirac s)
    rw [integral_dirac' _ _ (isBdd_V hκ').1.stronglyMeasurable,
      integral_dirac' _ _ (isBdd_V hf).1.stronglyMeasurable] at h1
    have h2 := abs_integral_le_of_bdd (μ := M.occ κ' (Measure.dirac s)) hgap
    rw [h1, abs_mul, abs_of_pos hγ] at h2
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hγ]
    linarith
  refine (abs_Q_sub_le (isBdd_V hκ') (isBdd_V hf) hV x).trans_eq ?_
  rw [hR]
  field_simp

/-! ### Differentiability -/

/-- The derivative `g ↦ g(s, a) - ∫ g(s, a') 𝛑(f)(da' | s)` of the log-density at `f`. -/
def dnormalise (M : RegMDP S A) (f : Bb (S × A)) : Bb (S × A) →L[ℝ] Bb (S × A) :=
  LinearMap.mkContinuous
    { toFun g := .mk (fun x ↦ g x - ∫ a, g (x.1, a) ∂M.policyB f x.1) (isBdd_sub_integral f g)
      map_add' g h := Bb.ext fun x ↦ by
        simp only [Bb.mk_apply, Bb.add_apply]
        rw [integral_add ((g.isBdd.section_right _).integrable _)
          ((h.isBdd.section_right _).integrable _)]
        ring
      map_smul' r g := Bb.ext fun x ↦ by
        simp only [Bb.mk_apply, Bb.smul_apply, RingHom.id_apply]
        rw [integral_const_mul]
        ring }
    2 fun g ↦ Bb.norm_le (by positivity) fun x ↦ (abs_sub _ _).trans (by
      have h1 := g.abs_apply_le x
      have h2 : |∫ a, g (x.1, a) ∂M.policyB f x.1| ≤ ‖g‖ :=
        abs_integral_le_of_bdd fun a ↦ g.abs_apply_le _
      linarith)

lemma dnormalise_apply (f g : Bb (S × A)) (x : S × A) :
    M.dnormalise f g x = g x - ∫ a, g (x.1, a) ∂M.policyB f x.1 := rfl

/-- **Proposition 3.7**. The map `f ↦ ln (d𝛑(f)/dμ)` from `B_b(S × A)` to `B_b(S × A)` is
differentiable, with the derivative `g ↦ g(s, a) - ∫ g(s, a') 𝛑(f)(da' | s)` at `f`, and the norm of
the derivative is at most `2`. -/
theorem hasFDerivAt_normalise (f : Bb (S × A)) :
    HasFDerivAt M.normalise (M.dnormalise f) f ∧ ‖M.dnormalise f‖ ≤ 2 := by
  refine ⟨hasFDerivAt_of_sq (C := 20) fun h hh ↦ Bb.norm_le (by positivity) fun x ↦ ?_,
    LinearMap.mkContinuous_norm_le _ zero_le_two _⟩
  have h1 := abs_log_integral_exp_add_sub_le (M := M) f h hh x.1
  rw [← abs_neg] at h1
  refine (congrArg abs ?_).trans_le h1
  change (f x + h x - log _) - (f x - log _) - (h x - _) = _
  ring

/-- The derivative `g ↦ ∫∫ g(s, a) 𝛑(f)(da | s) ν(ds)` of `f ↦ ∫ ln ∫ exp (f(s, a)) μ(da) ν(ds)`. -/
def dlogPartition (M : RegMDP S A) (ν : Measure S) [IsProbabilityMeasure ν] (f : Bb (S × A)) :
    Bb (S × A) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun g := ∫ s, ∫ a, g (s, a) ∂M.policyB f s ∂ν
      map_add' g h := by
        rw [← integral_add ((g.isBdd.integral_kernel _).integrable _)
          ((h.isBdd.integral_kernel _).integrable _)]
        exact integral_congr_ae (.of_forall fun s ↦
          integral_add ((g.isBdd.section_right s).integrable _)
            ((h.isBdd.section_right s).integrable _))
      map_smul' r g := by
        simp only [Bb.smul_apply, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    1 fun g ↦ by
      rw [one_mul]
      exact abs_integral_le_of_bdd fun s ↦ abs_integral_le_of_bdd fun a ↦ g.abs_apply_le _

lemma dlogPartition_apply (ν : Measure S) [IsProbabilityMeasure ν] (f g : Bb (S × A)) :
    M.dlogPartition ν f g = ∫ s, ∫ a, g (s, a) ∂M.policyB f s ∂ν := rfl

/-- **Proposition 3.9**. Let `ν ∈ 𝒫(S)`. The map `T(f) = ∫ ln (∫ exp (f(s, a)) μ(da)) ν(ds)` on
`B_b(S × A)` is differentiable, with the derivative `g ↦ ∫∫ g(s, a) 𝛑(f)(da | s) ν(ds)` at `f`, and
the norm of the derivative is at most `1`. -/
theorem hasFDerivAt_integral_logPartition (ν : Measure S) [IsProbabilityMeasure ν]
    (f : Bb (S × A)) :
    HasFDerivAt (fun f : Bb (S × A) ↦ ∫ s, log (∫ a, exp (f (s, a)) ∂M.μ) ∂ν)
      (M.dlogPartition ν f) f ∧ ‖M.dlogPartition ν f‖ ≤ 1 := by
  refine ⟨hasFDerivAt_of_sq (C := 20) fun h hh ↦ ?_,
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  have i := fun f : Bb (S × A) ↦ (f.isBdd.log_integral_exp M.μ).integrable ν
  have i' : Integrable (fun s ↦ log (∫ a, exp ((f + h) (s, a)) ∂M.μ)
      - log (∫ a, exp (f (s, a)) ∂M.μ)) ν := (i (f + h)).sub (i f)
  rw [dlogPartition_apply, ← integral_sub (i (f + h)) (i f),
    ← integral_sub i' ((h.isBdd.integral_kernel _).integrable _)]
  exact abs_integral_le_of_bdd fun s ↦ abs_log_integral_exp_add_sub_le f h hh s

/-! ### The Bregman divergence -/

/-- The Bregman divergence
`D_ν(f, g) = ∫ (Φ(f)(s) - Φ(g)(s) - ∫ (f(s, a) - g(s, a)) 𝛑(g)(da | s)) ν(ds)` with
`Φ(f)(s) = ln ∫ exp (f(s, a)) μ(da)`. -/
def bregman (M : RegMDP S A) (ν : Measure S) (f g : Bb (S × A)) : ℝ :=
  ∫ s, (log (∫ a, exp (f (s, a)) ∂M.μ) - log (∫ a, exp (g (s, a)) ∂M.μ)
    - ∫ a, (f (s, a) - g (s, a)) ∂M.policyB g s) ∂ν

/-- **Lemma 4.3**, for a general measure `ν` in place of `d^{𝛑(g)}_ρ`:
`D_ν(f, g) = ∫ KL(𝛑(g)(· | s) | 𝛑(f)(· | s)) ν(ds)`. -/
theorem bregman_eq_integral_klDiv (ν : Measure S) (f g : Bb (S × A)) :
    M.bregman ν f g = ∫ s, (klDiv (M.policyB g s) (M.policyB f s)).toReal ∂ν := by
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have h := toReal_klDiv_policyB_add (M.memPiMu_policyB g) g (f - g) s
  rw [add_sub_cancel, klDiv_self, integral_exp_policyB, add_sub_cancel,
    Real.log_div (integral_exp_pos' _ s).ne' (integral_exp_pos' _ s).ne'] at h
  simp only [ENNReal.toReal_zero, Bb.sub_apply] at h
  simp only
  linarith

end FisherRaoMDP.RegMDP
