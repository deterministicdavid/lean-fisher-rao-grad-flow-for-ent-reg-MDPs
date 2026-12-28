module

public import FisherRaoMDP.PerformanceDifference

/-!
# Policy mirror descent

* `RegMDP.IsMirrorDescent`: the policy mirror descent iteration, equation (2.18) of the paper.
* `RegMDP.isMirrorDescent_iff`: it is the explicit Euler scheme (2.17) for the log-densities. In
  particular the iteration exists for every initial policy in `Π_μ`.
* `RegMDP.gap_eq_gap_add`: the three point lemma (Lemma 4.9) for the linear functional
  `m ↦ ∫ δV^{π^n}_τ/δπ dm`. In this case it is an equality.
* `RegMDP.V_succ_le`: Lemma 4.10 of the paper (policy improvement).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

lemma tilted_add_const {μ : Measure A} [IsProbabilityMeasure μ] {h : A → ℝ} (hh : IsBdd h) (r : ℝ) :
    μ.tilted (fun a ↦ h a + r) = μ.tilted h := by
  obtain ⟨hm, C, hC⟩ := hh
  have he := integrable_exp_of_bdd (μ := μ) hm hC
  have := isProbabilityMeasure_tilted he
  rw [← tilted_const (μ.tilted h) r, tilted_tilted he]
  rfl

namespace RegMDP

variable (M : RegMDP S A)

/-! ### The update -/

/-- The objective of the mirror descent update (2.18) at the policy `κ` and the state `s`:
`∫ δV^κ_τ/δπ (s, a) (m(da) - κ(da | s)) + L KL(m | κ(· | s))`, with values in `(-∞, ∞]`. -/
def mirrorObj (L : ℝ) (κ : Kernel S A) [IsMarkovKernel κ] (s : S) (m : Measure A) : EReal :=
  ((∫ a, M.flatDeriv κ (s, a) ∂m - ∫ a, M.flatDeriv κ (s, a) ∂κ s : ℝ) : EReal)
    + ((ENNReal.ofReal L * klDiv m (κ s) : ℝ≥0∞) : EReal)

/-- `(π^n)` is given by policy mirror descent (2.18) with parameter `L`: `π^0 ∈ Π_μ`, and
`π^{n+1}(· | s)` minimises the objective at `π^n` over all of `𝒫(A)`, for every `n` and `s`. -/
structure IsMirrorDescent (L : ℝ) (κ : ℕ → Kernel S A) [∀ n, IsMarkovKernel (κ n)] : Prop where
  init : M.MemPiMu (κ 0)
  step : ∀ n s (m : Measure A) [IsProbabilityMeasure m],
    M.mirrorObj L (κ n) s (κ (n + 1) s) ≤ M.mirrorObj L (κ n) s m

variable {M} {κ κ' η : Kernel S A} [IsMarkovKernel κ] [IsMarkovKernel κ'] [IsMarkovKernel η]
  {f : S × A → ℝ} {L : ℝ}

lemma mirrorObj_eq (hL : 0 < L) (h : M.IsGibbs κ f) (s : S) (m : Measure A) :
    M.mirrorObj L κ s m = regObj L (κ s) (fun a ↦ M.bddDeriv κ f (s, a)) m := by
  rw [mirrorObj, integral_flatDeriv_self h.memPiMu, sub_zero]
  exact regObj_congr hL ((h.absolutelyContinuous s).ae_eq (flatDeriv_ae h s))

/-- The unique minimiser of the mirror descent objective, equation (1.9) of the paper. -/
lemma mirrorObj_min_iff (hL : 0 < L) (h : M.IsGibbs κ f) {s : S} {m₀ : Measure A}
    [IsProbabilityMeasure m₀] :
    (∀ (m : Measure A) [IsProbabilityMeasure m], M.mirrorObj L κ s m₀ ≤ M.mirrorObj L κ s m)
      ↔ m₀ = (κ s).tilted fun a ↦ -L⁻¹ * M.bddDeriv κ f (s, a) := by
  simp_rw [mirrorObj_eq hL h]
  obtain ⟨hq, C, hC⟩ := (isBdd_bddDeriv h).section_right s
  have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := κ s)
    (g := fun a ↦ -L⁻¹ * M.bddDeriv κ f (s, a)) (by fun_prop) (bdd_scale hC))
  rw [← regObj_eq_softmin_iff hL hq hC]
  refine ⟨fun hmin ↦ le_antisymm ?_ (softmin_le_regObj hL hq hC), fun he m _ ↦ ?_⟩
  · exact (hmin _).trans_eq ((regObj_eq_softmin_iff hL hq hC).2 rfl)
  · exact he.trans_le (softmin_le_regObj hL hq hC)

lemma tilted_bddDeriv (h : M.IsGibbs κ f) (s : S) :
    ((κ s).tilted fun a ↦ -L⁻¹ * M.bddDeriv κ f (s, a))
      = M.μ.tilted fun a ↦ f (s, a) + -L⁻¹ * M.bddDeriv κ f (s, a) := by
  obtain ⟨hm, C, hC⟩ := h.1.section_right s
  rw [h.2 s, tilted_tilted (integrable_exp_of_bdd hm hC)]
  rfl

/-- The next iterate lies in `Π_μ` again. -/
lemma memPiMu_of_min (hL : 0 < L) (hκ : M.MemPiMu κ)
    (hmin : ∀ s (m : Measure A) [IsProbabilityMeasure m],
      M.mirrorObj L κ s (κ' s) ≤ M.mirrorObj L κ s m) : M.MemPiMu κ' := by
  obtain ⟨f, h⟩ := hκ
  exact ⟨_, h.1.add ((isBdd_bddDeriv h).const_mul _), fun s ↦
    ((mirrorObj_min_iff hL h).1 (hmin s)).trans (tilted_bddDeriv h s)⟩

lemma IsMirrorDescent.memPiMu {κ : ℕ → Kernel S A} [∀ n, IsMarkovKernel (κ n)]
    (h : M.IsMirrorDescent L κ) (hL : 0 < L) (n : ℕ) : M.MemPiMu (κ n) := by
  induction n with
  | zero => exact h.init
  | succ n ih => exact memPiMu_of_min hL ih (h.step n)

/-! ### Three point lemma and policy improvement -/

/-- **Lemma 4.9** (three point lemma) for the linear functional `m ↦ ∫ δV^κ_τ/δπ (s, a) m(da)`,
where it holds with equality: if `κ'(· | s)` is the minimiser of the mirror descent objective at
`κ`, then for all `η ∈ Π_μ`,
`∫ δV^κ_τ/δπ dη + L KL(η | κ) = ∫ δV^κ_τ/δπ dκ' + L KL(κ' | κ) + L KL(η | κ')`. -/
lemma gap_eq_gap_add (hL : 0 < L) (hκ : M.MemPiMu κ) (hη : M.MemPiMu η)
    (hmin : ∀ s (m : Measure A) [IsProbabilityMeasure m],
      M.mirrorObj L κ s (κ' s) ≤ M.mirrorObj L κ s m) (s : S) :
    M.gap L η κ s = M.gap L κ' κ s + L * (klDiv (η s) (κ' s)).toReal := by
  have hκ' := memPiMu_of_min hL hκ hmin
  obtain ⟨f, h⟩ := id hκ
  obtain ⟨hq, C, hC⟩ := (isBdd_bddDeriv h).section_right s
  have hs := (mirrorObj_min_iff hL h).1 (hmin s)
  rw [gap, gap, integral_flatDeriv hη h, integral_flatDeriv hκ' h,
    integral_add_klDiv_eq hL hq hC ((klDiv_policy hη hκ).1 s),
    integral_add_klDiv_eq hL hq hC ((klDiv_policy hκ' hκ).1 s), ← hs, klDiv_self]
  simp

lemma gap_self (hκ : M.MemPiMu κ) (s : S) : M.gap L κ κ s = 0 := by
  rw [gap, integral_flatDeriv_self hκ, klDiv_self]; simp

/-- Equation `eq:imp_proof_2` of the paper. -/
lemma gap_nonpos (hL : 0 < L) (hκ : M.MemPiMu κ)
    (hmin : ∀ s (m : Measure A) [IsProbabilityMeasure m],
      M.mirrorObj L κ s (κ' s) ≤ M.mirrorObj L κ s m) (s : S) : M.gap L κ' κ s ≤ 0 := by
  have h := gap_eq_gap_add hL hκ hκ hmin s
  rw [gap_self hκ] at h
  linarith [mul_nonneg hL.le (ENNReal.toReal_nonneg (a := klDiv (κ s) (κ' s)))]

omit [IsMarkovKernel κ'] in
lemma gap_mono {L' : ℝ} (h : L ≤ L') (s : S) : M.gap L κ' κ s ≤ M.gap L' κ' κ s :=
  add_le_add_right (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg) _

/-- One step of mirror descent: `V^{n+1} - V^n ≤ gap_τ ≤ gap_L ≤ 0`. -/
lemma V_sub_le_of_min (hL : M.τ ≤ L) (hκ : M.MemPiMu κ)
    (hmin : ∀ s (m : Measure A) [IsProbabilityMeasure m],
      M.mirrorObj L κ s (κ' s) ≤ M.mirrorObj L κ s m) (s : S) :
    M.V κ' s - M.V κ s ≤ M.gap L κ' κ s :=
  have hL0 := M.τ_pos.trans_le hL
  (V_sub_le_gap (memPiMu_of_min hL0 hκ hmin) hκ
    (fun s ↦ (gap_mono hL s).trans (gap_nonpos hL0 hκ hmin s)) s).trans (gap_mono hL s)

/-- **Lemma 4.10** (policy improvement), pointwise in the state. -/
theorem V_succ_le {κ : ℕ → Kernel S A} [∀ n, IsMarkovKernel (κ n)]
    (h : M.IsMirrorDescent L κ) (hL : M.τ ≤ L) (n : ℕ) (s : S) :
    M.V (κ (n + 1)) s ≤ M.V (κ n) s :=
  have hL0 := M.τ_pos.trans_le hL
  sub_nonpos.1 ((V_sub_le_of_min hL (h.memPiMu hL0 n) (h.step n) s).trans
    (gap_nonpos hL0 (h.memPiMu hL0 n) (h.step n) s))

/-! ### Equivalence with the Euler scheme -/

variable (M) in
/-- `𝛑(Z)(da | s) ∝ exp (Z(s, a)) μ(da)` for `Z ∈ B_b(S × A)`. -/
def piOf (Z : {f : S × A → ℝ // IsBdd f}) : Kernel S A := gibbsKernel M.μ Z.1 Z.2.1

instance (Z : {f : S × A → ℝ // IsBdd f}) : IsMarkovKernel (M.piOf Z) :=
  isMarkovKernel_gibbsKernel M.μ Z.2

lemma isGibbs_piOf (Z : {f : S × A → ℝ // IsBdd f}) : M.IsGibbs (M.piOf Z) Z.1 :=
  ⟨Z.2, fun _ ↦ rfl⟩

variable (M L) in
/-- One step of the Euler scheme (2.17):
`Z ↦ Z - L⁻¹ (Q^{𝛑(Z)}_τ + τ Z - V^{𝛑(Z)}_τ)`. -/
def eulerStep (Z : {f : S × A → ℝ // IsBdd f}) : {f : S × A → ℝ // IsBdd f} :=
  ⟨fun x ↦ Z.1 x - L⁻¹ * (M.Q (M.V (M.piOf Z)) x + M.τ * Z.1 x - M.V (M.piOf Z) x.1),
    have hV := isBdd_V (isGibbs_piOf (M := M) Z).memPiMu
    Z.2.sub ((((isBdd_Q hV).add (Z.2.const_mul _)).sub (hV.comp measurable_fst)).const_mul _)⟩

/-- The minimiser of the mirror descent objective at `𝛑(Z)` is given by the Euler step. -/
lemma mirrorObj_min_iff_euler (hL : 0 < L) (Z : {f : S × A → ℝ // IsBdd f}) {s : S}
    {m₀ : Measure A} [IsProbabilityMeasure m₀] :
    (∀ (m : Measure A) [IsProbabilityMeasure m],
      M.mirrorObj L (M.piOf Z) s m₀ ≤ M.mirrorObj L (M.piOf Z) s m)
      ↔ m₀ = M.piOf (M.eulerStep L Z) s := by
  have h := isGibbs_piOf (M := M) Z
  rw [mirrorObj_min_iff hL h, tilted_bddDeriv h, (isGibbs_piOf (M.eulerStep L Z)).2 s,
    ← tilted_add_const ((M.eulerStep L Z).2.section_right s)
      (L⁻¹ * M.τ * log (∫ a, exp (Z.1 (s, a)) ∂M.μ))]
  have : ∀ a, Z.1 (s, a) + -L⁻¹ * M.bddDeriv (M.piOf Z) Z.1 (s, a)
      = (M.eulerStep L Z).1 (s, a) + L⁻¹ * M.τ * log (∫ a, exp (Z.1 (s, a)) ∂M.μ) := fun a ↦ by
    simp only [bddDeriv, eulerStep]; ring
  simp_rw [this]

lemma mirrorObj_congr (h : κ = κ') (s : S) (m : Measure A) :
    M.mirrorObj L κ s m = M.mirrorObj L κ' s m := by
  subst h; rfl

/-- The mirror descent iterations (2.18) are exactly the policies `π^n = 𝛑(Z^n)` with `(Z^n)` given
by the Euler scheme (2.17) from some `Z^0 ∈ B_b(S × A)`. -/
theorem isMirrorDescent_iff (hL : 0 < L) {κ : ℕ → Kernel S A} [∀ n, IsMarkovKernel (κ n)] :
    M.IsMirrorDescent L κ
      ↔ ∃ Z₀ : {f : S × A → ℝ // IsBdd f}, ∀ n, κ n = M.piOf ((M.eulerStep L)^[n] Z₀) := by
  constructor
  · intro h
    obtain ⟨f, hf, h0⟩ := h.init
    refine ⟨⟨f, hf⟩, fun n ↦ ?_⟩
    induction n with
    | zero => exact Kernel.ext h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine Kernel.ext fun s ↦ (mirrorObj_min_iff_euler hL _).1 fun m _ ↦ ?_
      rw [← mirrorObj_congr ih, ← mirrorObj_congr ih]
      exact h.step n s m
  · rintro ⟨Z₀, h⟩
    refine ⟨⟨Z₀.1, Z₀.2, fun s ↦ by rw [h 0]; rfl⟩, fun n s m _ ↦ ?_⟩
    rw [mirrorObj_congr (h n), mirrorObj_congr (h n)]
    refine (mirrorObj_min_iff_euler hL _).2 ?_ m
    rw [h (n + 1), Function.iterate_succ_apply']

end RegMDP

end FisherRaoMDP
