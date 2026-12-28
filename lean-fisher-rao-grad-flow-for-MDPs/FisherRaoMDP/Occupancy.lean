module

public import FisherRaoMDP.Defs

/-!
# Occupancy measures

The state transition kernel `P_π` and the occupancy measure `d^π_ρ` of a stationary policy `π`
(equations (2.8) and following of the paper).

The main tool is the identity `d^π_ρ = (1 - γ) ρ + γ d^π_ρ P_π` (`RegMDP.occ_eq`). It gives the
bound `(1 - γ) ρ ≤ d^π_ρ` and, without any Neumann series, the resolvent formula of Lemma 3.2
integrated against `ρ` (`RegMDP.resolvent`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

lemma integral_measure_comp {K : Kernel S S} {d : Measure S} [IsFiniteMeasure d] {W : S → ℝ}
    (h : Integrable W (K ∘ₘ d)) : ∫ s, W s ∂(K ∘ₘ d) = ∫ s, ∫ s', W s' ∂K s ∂d := by
  rw [Measure.comp_eq_comp_const_apply] at h ⊢
  rw [Kernel.integral_comp h, Kernel.const_apply]

namespace RegMDP

variable (M : RegMDP S A)

/-- The state transition kernel `P_π(ds' | s) = ∫ P(ds' | s, a) π(da | s)`. -/
def stateKernel (κ : Kernel S A) : Kernel S S := (κ ⊗ₖ M.P).snd

/-- The occupancy measure `d^π_ρ = (1 - γ) ∑ γ^n ρ P_π^n` of the stationary policy `κ` with initial
distribution `ρ`. In particular `d^π(· | s)` is `M.occ κ (dirac s)`. -/
def occ (κ : Kernel S A) (ρ : Measure S) : Measure S :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 - M.γ) * M.γ ^ n) • ((M.stateKernel κ ^ n) ∘ₘ ρ)

lemma one_sub_γ_pos : 0 < 1 - M.γ := by linarith [M.γ_lt_one]

/-- `d = (1 - γ) ρ + γ d P_π`. -/
lemma occ_eq (κ : Kernel S A) (ρ : Measure S) : M.occ κ ρ = ENNReal.ofReal (1 - M.γ) • ρ
    + ENNReal.ofReal M.γ • (M.stateKernel κ ∘ₘ M.occ κ ρ) := by
  ext B hB
  have hstep : ∀ n : ℕ, ∫⁻ s, M.stateKernel κ s B ∂((M.stateKernel κ ^ n) ∘ₘ ρ)
      = ((M.stateKernel κ ^ (n + 1)) ∘ₘ ρ) B := fun n ↦ by
    have : M.stateKernel κ ^ (n + 1) = M.stateKernel κ ∘ₖ (M.stateKernel κ ^ n) := pow_succ' _ _
    rw [this, ← Measure.comp_assoc, Measure.bind_apply hB (Kernel.aemeasurable _)]
  have hγ : ∀ n : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ (n + 1))
      = ENNReal.ofReal M.γ * ENNReal.ofReal ((1 - M.γ) * M.γ ^ n) := fun n ↦ by
    rw [← ENNReal.ofReal_mul M.γ_nonneg]; congr 1; ring
  have hid : (M.stateKernel κ ^ 0 : Kernel S S) ∘ₘ ρ = ρ := by
    rw [pow_zero]; exact Measure.id_comp
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  conv_rhs => rw [occ, lintegral_sum_measure]
  rw [occ, Measure.sum_apply _ hB, tsum_eq_zero_add' CompleteLattice.summable]
  simp_rw [lintegral_smul_measure, hstep, _root_.smul_apply, hγ, smul_eq_mul, mul_assoc,
    ENNReal.tsum_mul_left, hid, pow_zero, mul_one]

/-- `(1 - γ) ρ ≤ d^π_ρ`. -/
lemma smul_le_occ (κ : Kernel S A) (ρ : Measure S) :
    ENNReal.ofReal (1 - M.γ) • ρ ≤ M.occ κ ρ := by
  conv_rhs => rw [M.occ_eq κ ρ]
  exact Measure.le_add_right le_rfl

variable (κ : Kernel S A) [IsMarkovKernel κ] (ρ : Measure S) [IsProbabilityMeasure ρ]

instance : IsMarkovKernel (M.stateKernel κ) := by unfold stateKernel; infer_instance

instance : IsProbabilityMeasure (M.occ κ ρ) := by
  have hpow : ∀ n : ℕ, IsMarkovKernel (M.stateKernel κ ^ n) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
    | succ n ih =>
      rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((M.stateKernel κ ^ n) ∘ₖ _))
  constructor
  rw [occ, Measure.sum_apply _ .univ]
  simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg M.one_sub_γ_pos.le (pow_nonneg M.γ_nonneg n))
    ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one, mul_inv_cancel₀ M.one_sub_γ_pos.ne',
    ENNReal.ofReal_one]

variable {κ} in
lemma integral_stateKernel {W : S → ℝ} (hW : IsBdd W) (s : S) :
    ∫ s', W s' ∂M.stateKernel κ s = ∫ a, ∫ s', W s' ∂M.P (s, a) ∂κ s := by
  obtain ⟨hm, C, hC⟩ := hW
  have hi : Integrable (fun x : A × S ↦ W x.2) ((κ ⊗ₖ M.P) s) :=
    integrable_of_bdd (by fun_prop) fun x ↦ hC _
  rw [stateKernel, Kernel.snd_apply, integral_map measurable_snd.aemeasurable
    hm.aestronglyMeasurable, ProbabilityTheory.integral_compProd hi]

variable {κ} in
/-- Lemma 3.2 of the paper, integrated against `ρ`: if `W = F + γ P_π W`, then
`(1 - γ) ∫ W dρ = ∫ F dd^π_ρ`. -/
lemma resolvent {W F : S → ℝ} (hW : IsBdd W) (hF : IsBdd F)
    (h : ∀ s, W s = F s + M.γ * ∫ s', W s' ∂M.stateKernel κ s) :
    (1 - M.γ) * ∫ s, W s ∂ρ = ∫ s, F s ∂M.occ κ ρ := by
  obtain ⟨hWm, C, hC⟩ := hW
  obtain ⟨hFm, D, hD⟩ := hF
  have hi : ∀ (ν : Measure S) [IsFiniteMeasure ν], Integrable W ν := fun ν _ ↦
    integrable_of_bdd hWm hC
  have hPm : Measurable fun s ↦ ∫ s', W s' ∂M.stateKernel κ s :=
    (hWm.stronglyMeasurable.integral_kernel (κ := M.stateKernel κ)).measurable
  have h1 : ∫ s, W s ∂M.occ κ ρ = (1 - M.γ) * ∫ s, W s ∂ρ
      + M.γ * ∫ s, ∫ s', W s' ∂M.stateKernel κ s ∂M.occ κ ρ := by
    conv_lhs => rw [M.occ_eq κ ρ]
    rw [integral_add_measure ((hi ρ).smul_measure ENNReal.ofReal_ne_top)
      ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_measure_comp (hi _), ENNReal.toReal_ofReal M.one_sub_γ_pos.le,
      ENNReal.toReal_ofReal M.γ_nonneg, smul_eq_mul, smul_eq_mul]
  have h2 : ∫ s, W s ∂M.occ κ ρ = ∫ s, F s ∂M.occ κ ρ
      + M.γ * ∫ s, ∫ s', W s' ∂M.stateKernel κ s ∂M.occ κ ρ := by
    rw [← integral_const_mul, ← integral_add (integrable_of_bdd hFm hD)
      ((integrable_of_bdd hPm fun s ↦ abs_integral_le_of_bdd hC).const_mul _)]
    exact integral_congr_ae (.of_forall h)
  linarith

end RegMDP

end FisherRaoMDP
