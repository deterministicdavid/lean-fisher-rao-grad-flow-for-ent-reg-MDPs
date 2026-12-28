module

public import FisherRaoMDP.MirrorDescent

/-!
# Convergence of policy mirror descent

`RegMDP.convergence_mirror_descent` is Theorem 2.14 of the paper: the `O(1/n)` bound for every
initial distribution, and the exponential bound when `d^{π^*_τ}_ρ` has a bounded density with
respect to `ρ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

/-! ### Two recursive inequalities -/

lemma sublinear_of_step {δ y a : ℕ → ℝ} {L T g : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hg : 0 ≤ g)
    (hy : ∀ n, 0 ≤ y n) (ha : ∀ n, 0 ≤ a n) (hδ : ∀ n, δ (n + 1) ≤ δ n)
    (h : ∀ n, L * y (n + 1) - L * y n ≤ -g * δ n - T * y n - (a (n + 1) - a n)) (n : ℕ) :
    n * (g * δ n) ≤ L * y 0 + a 0 := by
  suffices H : L * y n + a n + n * (g * δ n) ≤ L * y 0 + a 0 by
    nlinarith [mul_nonneg hL (hy n), ha n]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left (hδ n) hg
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    push_cast
    nlinarith [h n, mul_nonneg hT (hy n)]

lemma geometric_of_step {δ y : ℕ → ℝ} {L T g ξ : ℝ} (hT : 0 < T) (hg : 0 < g) (hTL : T ≤ L)
    (hLξ : L ≤ ξ * T) (hy : ∀ n, 0 ≤ y n)
    (h : ∀ n, L * y (n + 1) - L * y n ≤ -g * δ n - T * y n - g * ξ * (δ (n + 1) - δ n)) (n : ℕ) :
    δ n + L / (g * ξ) * y n ≤ ((ξ - 1) / ξ) ^ n * (δ 0 + L / (g * ξ) * y 0) := by
  have hξ : 1 ≤ ξ := le_of_mul_le_mul_right (by linarith) hT
  have hξ0 : 0 < ξ := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : 0 ≤ (ξ - 1) / ξ := div_nonneg (by linarith) hξ0.le
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih hc).trans_eq (by ring))
    have h1 : (L - T) * y n ≤ L * (ξ - 1) / ξ * y n := by
      refine mul_le_mul_of_nonneg_right ?_ (hy n)
      rw [le_div_iff₀ hξ0]; nlinarith
    have e1 : g * ξ * (δ (n + 1) + L / (g * ξ) * y (n + 1))
        = g * ξ * δ (n + 1) + L * y (n + 1) := by field_simp
    have e2 : g * ξ * ((ξ - 1) / ξ * (δ n + L / (g * ξ) * y n))
        = g * (ξ - 1) * δ n + L * (ξ - 1) / ξ * y n := by field_simp
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < g * ξ)
    rw [e1, e2]
    nlinarith [h n]

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace RegMDP

variable {M : RegMDP S A}

/-! ### The optimal policy -/

section Optimal

variable [MeasurableSpace.CountablyGenerated A]

lemma exists_optV (M : RegMDP S A) : IsBdd M.optV ∧ ∀ s, (M.optV s : EReal) = M.optValue s := by
  obtain ⟨v, hv, hopt, -⟩ := M.dpp
  have h : M.optV = v := funext fun s ↦ by rw [optV, hopt, EReal.toReal_coe]
  exact ⟨h ▸ hv, fun s ↦ by rw [h, hopt]⟩

lemma isBdd_optV (M : RegMDP S A) : IsBdd M.optV := M.exists_optV.1

/-- The optimal value function is finite, so that `optV` is `V^*_τ`. -/
lemma coe_optV (M : RegMDP S A) (s : S) : (M.optV s : EReal) = M.optValue s := M.exists_optV.2 s

lemma optV_le_V {κ : Kernel S A} [IsMarkovKernel κ] (hκ : M.MemPiMu κ) (s : S) :
    M.optV s ≤ M.V κ s := by
  rw [← EReal.coe_le_coe_iff, M.coe_optV, coe_V hκ]
  exact iInf_le _ _

/-- The policy `π^*_τ(da | s) = exp (-(Q^*_τ(s, a) - V^*_τ(s)) / τ) μ(da)` lies in `Π_μ`, and its
value function is `V^*_τ`. -/
lemma optimal_spec {κs : Kernel S A} [IsMarkovKernel κs]
    (hs : ∀ s, κs s = M.μ.withDensity fun a ↦
      ENNReal.ofReal (exp (-(M.Q M.optV (s, a) - M.optV s) / M.τ))) :
    M.MemPiMu κs ∧ M.V κs = M.optV := by
  have hV := M.isBdd_optV
  let g : S × A → ℝ := fun x ↦ -M.τ⁻¹ * (M.Q M.optV x - M.optV x.1)
  have hg : IsBdd g := ((isBdd_Q hV).sub (hV.comp measurable_fst)).const_mul _
  have hgs : ∀ s a, -(M.Q M.optV (s, a) - M.optV s) / M.τ = g (s, a) := fun s a ↦ by
    simp only [g]; ring
  simp_rw [hgs] at hs
  refine ⟨⟨g, hg, fun s ↦ ?_⟩, ?_⟩
  · obtain ⟨hm, C, hC⟩ := hg.section_right s
    have h1 : ∫ a, exp (g (s, a)) ∂M.μ = 1 := by
      have h2 : (κs s) Set.univ = 1 := measure_univ
      rw [hs, withDensity_apply _ .univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_of_bdd hm hC)
          (.of_forall fun a ↦ Real.exp_nonneg _)] at h2
      exact ENNReal.ofReal_eq_one.1 h2
    rw [hs, Measure.tilted, h1]
    simp
  · obtain ⟨v, -, hopt, -, -, -, κ, hκ, hκs, hval⟩ := M.dpp
    have hv : M.optV = v := funext fun s ↦ by rw [optV, hopt, EReal.toReal_coe]
    have : κs = κ := Kernel.ext fun s ↦ by
      rw [hs, hκs]
      congr 1 with a
      rw [← hgs, hv]
    subst this
    exact funext fun s ↦ by rw [V, hval, optV]

end Optimal

/-! ### One step of the iteration -/

section Step

variable {κs : Kernel S A} [IsMarkovKernel κs] {κ : ℕ → Kernel S A} [∀ n, IsMarkovKernel (κ n)]
  {L : ℝ} (ρ : Measure S) [IsProbabilityMeasure ρ]

/-- The three point lemma integrated against `d^{π^*}_ρ`, combined with performance difference. -/
lemma step_eq (hL : 0 < L) (hκ : M.IsMirrorDescent L κ) (hκs : M.MemPiMu κs) (n : ℕ) :
    L * ∫ s, (klDiv (κs s) (κ (n + 1) s)).toReal ∂M.occ κs ρ
        - L * ∫ s, (klDiv (κs s) (κ n s)).toReal ∂M.occ κs ρ
      = -(1 - M.γ) * (∫ s, M.V (κ n) s ∂ρ - ∫ s, M.V κs s ∂ρ)
        - M.τ * ∫ s, (klDiv (κs s) (κ n s)).toReal ∂M.occ κs ρ
        - ∫ s, M.gap L (κ (n + 1)) (κ n) s ∂M.occ κs ρ := by
  have hn := hκ.memPiMu hL
  have hkl := fun k ↦ (klDiv_policy hκs (hn k)).2.integrable (M.occ κs ρ)
  have hgap := (isBdd_gap (hn (n + 1)) (hn n) L).integrable (M.occ κs ρ)
  have hgap' := (isBdd_gap hκs (hn n) M.τ).integrable (M.occ κs ρ)
  have key : ∀ s, L * (klDiv (κs s) (κ (n + 1) s)).toReal
      = M.gap M.τ κs (κ n) s + (L - M.τ) * (klDiv (κs s) (κ n s)).toReal
        - M.gap L (κ (n + 1)) (κ n) s := fun s ↦ by
    have h := gap_eq_gap_add hL (hn n) hκs (hκ.step n) s
    unfold gap at h ⊢
    linarith
  have hsum : Integrable (fun s ↦ M.gap M.τ κs (κ n) s
      + (L - M.τ) * (klDiv (κs s) (κ n s)).toReal) (M.occ κs ρ) :=
    hgap'.add ((hkl n).const_mul _)
  rw [← integral_const_mul, integral_congr_ae (.of_forall key), integral_sub hsum hgap,
    integral_add hgap' ((hkl n).const_mul _), integral_const_mul,
    integral_gap hκs (hn n)]
  ring

end Step

/-! ### The theorem -/

/-- **Theorem 2.14.** Let `(π^n)` be given by policy mirror descent (2.18) with parameter `L ≥ τ`
(denoted `λ` in the paper) from `π^0 ∈ Π_μ`, and let
`π^*_τ(da | s) = exp (-(Q^*_τ(s, a) - V^*_τ(s)) / τ) μ(da)`. Then for all `ρ ∈ 𝒫(S)`:
* `0 ≤ V^{π^n}_τ(ρ) - V^*_τ(ρ)` for all `n`;
* `V^{π^n}_τ(ρ) - V^*_τ(ρ) ≤ (1 - γ)⁻¹ (L ∫ KL(π^*_τ | π^0) dd^{π^*_τ}_ρ
  + ∫ (V^{π^0}_τ - V^*_τ) dd^{π^*_τ}_ρ) / n` for all `n ≥ 1`;
* if `d^{π^*_τ}_ρ` has a density `h ∈ B_b(S)` with respect to `ρ`, `ξ = (1 - γ)⁻¹ ‖h‖` and
  `L ≤ ξ τ`, then `V^{π^n}_τ(ρ) - V^*_τ(ρ) + L / ((1 - γ) ξ) ∫ KL(π^*_τ | π^n) dd^{π^*_τ}_ρ` is at
  most `((ξ - 1) / ξ)^n` times its value at `n = 0`. -/
theorem convergence_mirror_descent [MeasurableSpace.CountablyGenerated A] {L : ℝ} (hL : M.τ ≤ L)
    {κ : ℕ → Kernel S A} [∀ n, IsMarkovKernel (κ n)] (hκ : M.IsMirrorDescent L κ)
    {κs : Kernel S A} [IsMarkovKernel κs]
    (hs : ∀ s, κs s = M.μ.withDensity fun a ↦
      ENNReal.ofReal (exp (-(M.Q M.optV (s, a) - M.optV s) / M.τ)))
    (ρ : Measure S) [IsProbabilityMeasure ρ] :
    (∀ n, 0 ≤ ∫ s, M.V (κ n) s ∂ρ - ∫ s, M.optV s ∂ρ) ∧
    (∀ n : ℕ, 1 ≤ n → ∫ s, M.V (κ n) s ∂ρ - ∫ s, M.optV s ∂ρ
      ≤ 1 / (1 - M.γ) * (L * ∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂M.occ κs ρ
          + ∫ s, (M.V (κ 0) s - M.optV s) ∂M.occ κs ρ) * (1 / n)) ∧
    ∀ (h : S → ℝ) (ξ : ℝ), IsBdd h →
      M.occ κs ρ = ρ.withDensity (fun s ↦ ENNReal.ofReal (h s)) →
      ξ = (1 - M.γ)⁻¹ * ⨆ s, |h s| → L ≤ ξ * M.τ → ∀ n : ℕ,
      ∫ s, M.V (κ n) s ∂ρ - ∫ s, M.optV s ∂ρ
          + L / ((1 - M.γ) * ξ) * ∫ s, (klDiv (κs s) (κ n s)).toReal ∂M.occ κs ρ
        ≤ ((ξ - 1) / ξ) ^ n * (∫ s, M.V (κ 0) s ∂ρ - ∫ s, M.optV s ∂ρ
          + L / ((1 - M.γ) * ξ) * ∫ s, (klDiv (κs s) (κ 0 s)).toReal ∂M.occ κs ρ) := by
  have hL0 := M.τ_pos.trans_le hL
  have hγ := M.one_sub_γ_pos
  have hn := hκ.memPiMu hL0
  obtain ⟨hκs, hVs⟩ := optimal_spec hs
  have hVb := fun n ↦ isBdd_V (hn n)
  have hOb := M.isBdd_optV
  have hy : ∀ n, 0 ≤ ∫ s, (klDiv (κs s) (κ n s)).toReal ∂M.occ κs ρ := fun n ↦
    integral_nonneg fun s ↦ ENNReal.toReal_nonneg
  have hstep := step_eq ρ hL0 hκ hκs
  rw [hVs] at hstep
  refine ⟨fun n ↦ sub_nonneg.2 (integral_mono (hOb.integrable _) ((hVb n).integrable _)
    (optV_le_V (hn n))), fun n hn1 ↦ ?_, fun h ξ hh hocc hξ hLξ n ↦ ?_⟩
  · -- the `O(1/n)` bound
    have hsub := sublinear_of_step (δ := fun n ↦ ∫ s, M.V (κ n) s ∂ρ - ∫ s, M.optV s ∂ρ)
      (y := fun n ↦ ∫ s, (klDiv (κs s) (κ n s)).toReal ∂M.occ κs ρ)
      (a := fun n ↦ ∫ s, (M.V (κ n) s - M.optV s) ∂M.occ κs ρ) M.τ_pos.le hL0.le hγ.le hy
      (fun n ↦ integral_nonneg fun s ↦ sub_nonneg.2 (optV_le_V (hn n) s))
      (fun n ↦ sub_le_sub_right (integral_mono ((hVb _).integrable _) ((hVb _).integrable _)
        (V_succ_le hκ hL n)) _) (fun n ↦ ?_) n
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [one_div, one_div, ← div_eq_mul_inv, le_div_iff₀ hn0, ← div_eq_inv_mul, le_div_iff₀ hγ]
      linarith
    · have h1 : ∫ s, (M.V (κ (n + 1)) s - M.optV s) ∂M.occ κs ρ
          - ∫ s, (M.V (κ n) s - M.optV s) ∂M.occ κs ρ
          ≤ ∫ s, M.gap L (κ (n + 1)) (κ n) s ∂M.occ κs ρ := by
        rw [← integral_sub (((hVb _).sub hOb).integrable _) (((hVb _).sub hOb).integrable _)]
        refine integral_mono ((((hVb _).sub hOb).sub ((hVb _).sub hOb)).integrable _)
          ((isBdd_gap (hn _) (hn n) L).integrable _) fun s ↦ ?_
        have := V_sub_le_of_min hL (hn n) (hκ.step n) s
        simp only
        linarith
      linarith [hstep n]
  · -- the exponential bound
    refine geometric_of_step (δ := fun n ↦ ∫ s, M.V (κ n) s ∂ρ - ∫ s, M.optV s ∂ρ)
      (y := fun n ↦ ∫ s, (klDiv (κs s) (κ n s)).toReal ∂M.occ κs ρ) M.τ_pos hγ hL hLξ hy
      (fun n ↦ ?_) n
    obtain ⟨-, C, hC⟩ := hh
    have hbdd : BddAbove (Set.range fun s ↦ |h s|) := ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩
    have hξ0 : 0 ≤ ξ := hξ ▸ mul_nonneg (inv_nonneg.2 hγ.le) (Real.iSup_nonneg fun s ↦ abs_nonneg _)
    -- `d^{π^*}_ρ ≤ ξ d^{π^{n+1}}_ρ`
    have hle : M.occ κs ρ ≤ ENNReal.ofReal ξ • M.occ (κ (n + 1)) ρ := by
      calc M.occ κs ρ ≤ ENNReal.ofReal (ξ * (1 - M.γ)) • ρ := by
            rw [hocc, ← withDensity_const]
            refine withDensity_mono (.of_forall fun s ↦ ENNReal.ofReal_le_ofReal ?_)
            rw [hξ, mul_comm, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
            exact (le_abs_self _).trans (le_ciSup hbdd s)
        _ = ENNReal.ofReal ξ • ENNReal.ofReal (1 - M.γ) • ρ := by
            rw [ENNReal.ofReal_mul hξ0, smul_smul]
        _ ≤ ENNReal.ofReal ξ • M.occ (κ (n + 1)) ρ := by
            gcongr; exact M.smul_le_occ _ _
    have hgb := isBdd_gap (hn (n + 1)) (hn n) L
    have hgn := gap_nonpos hL0 (hn n) (hκ.step n)
    have h1 := integral_mono_measure hle (f := fun s ↦ -M.gap L (κ (n + 1)) (κ n) s)
      (.of_forall fun s ↦ neg_nonneg.2 (hgn s))
      ((hgb.integrable _).neg.smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hξ0, smul_eq_mul, integral_neg,
      integral_neg] at h1
    have h2 : ∫ s, M.gap M.τ (κ (n + 1)) (κ n) s ∂M.occ (κ (n + 1)) ρ
        ≤ ∫ s, M.gap L (κ (n + 1)) (κ n) s ∂M.occ (κ (n + 1)) ρ :=
      integral_mono ((isBdd_gap (hn _) (hn n) _).integrable _) (hgb.integrable _) (gap_mono hL)
    rw [integral_gap (hn _) (hn n)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hξ0
    linarith [hstep n]

/-- The setting of the paper, Polish state and action spaces. The hypotheses of
`convergence_mirror_descent` can be met for every initial `Z₀ ∈ B_b(S × A)`: the Euler scheme (2.17)
gives a mirror descent iteration, and the policy `π^*_τ` exists. -/
example [TopologicalSpace S] [PolishSpace S] [BorelSpace S] [TopologicalSpace A] [PolishSpace A]
    [BorelSpace A] (M : RegMDP S A) {L : ℝ} (hL : M.τ ≤ L) (Z₀ : {f : S × A → ℝ // IsBdd f})
    (ρ : Measure S) [IsProbabilityMeasure ρ] :
    ∃ (κs : Kernel S A) (_ : IsMarkovKernel κs), (∀ s, M.value (.stationary κs) s = M.optValue s) ∧
      ∀ n : ℕ, 1 ≤ n → ∫ s, M.V (M.piOf ((M.eulerStep L)^[n] Z₀)) s ∂ρ - ∫ s, M.optV s ∂ρ
        ≤ 1 / (1 - M.γ) * (L * ∫ s, (klDiv (κs s) (M.piOf Z₀ s)).toReal ∂M.occ κs ρ
          + ∫ s, (M.V (M.piOf Z₀) s - M.optV s) ∂M.occ κs ρ) * (1 / n) := by
  obtain ⟨v, -, hopt, -, -, -, κs, hκs, hs, hval⟩ := M.dpp
  have hv : M.optV = v := funext fun s ↦ by rw [optV, hopt, EReal.toReal_coe]
  have hκ : M.IsMirrorDescent L fun n ↦ M.piOf ((M.eulerStep L)^[n] Z₀) :=
    (isMirrorDescent_iff (M.τ_pos.trans_le hL)).2 ⟨Z₀, fun _ ↦ rfl⟩
  exact ⟨κs, hκs, hval, (convergence_mirror_descent hL hκ (hv ▸ hs) ρ).2.1⟩

end RegMDP

end FisherRaoMDP
