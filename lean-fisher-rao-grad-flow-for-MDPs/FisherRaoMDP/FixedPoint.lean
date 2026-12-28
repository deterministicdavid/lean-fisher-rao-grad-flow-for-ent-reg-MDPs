module

public import Mathlib

/-!
# Contractions on bounded measurable functions

The Banach fixed point theorem on the space `B_b(S)` of bounded measurable functions, realised as
the closed subset of measurable elements of Mathlib's `ℓ^∞(S)`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace FisherRaoMDP

variable {S : Type*} [MeasurableSpace S]

/-- `v ∈ B_b(S)`: `v` is measurable and bounded. -/
def IsBdd (v : S → ℝ) : Prop := Measurable v ∧ ∃ C, ∀ s, |v s| ≤ C

/-- A map preserving `B_b(S)` which contracts the supremum distance by `γ < 1` has exactly one
fixed point in `B_b(S)`. -/
theorem exists_unique_fixedPoint {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (T : (S → ℝ) → S → ℝ)
    (hT : ∀ u, IsBdd u → IsBdd (T u))
    (hc : ∀ u v, IsBdd u → IsBdd v → ∀ C, (∀ s, |u s - v s| ≤ C) → ∀ s, |T u s - T v s| ≤ γ * C) :
    ∃ v, IsBdd v ∧ T v = v ∧ ∀ u, IsBdd u → T u = u → u = v := by
  let X := {f : lp (fun _ : S ↦ ℝ) ∞ // Measurable (f : S → ℝ)}
  have hclosed : IsClosed {f : lp (fun _ : S ↦ ℝ) ∞ | Measurable (f : S → ℝ)} := by
    refine isClosed_of_closure_subset fun f hf ↦ ?_
    obtain ⟨F, hF, hlim⟩ := mem_closure_iff_seq_limit.1 hf
    refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun s ↦ ?_)
    exact ((lp.evalCLM ℝ (fun _ : S ↦ ℝ) ∞ s).continuous.tendsto f).comp hlim
  have : CompleteSpace X := hclosed.completeSpace_coe
  have : Nonempty X := ⟨⟨0, by rw [FunLike.coe_zero]; exact measurable_zero⟩⟩
  have hX : ∀ f : X, IsBdd (f.1 : S → ℝ) := fun f ↦
    ⟨f.2, ‖f.1‖, fun s ↦ lp.norm_apply_le_norm (by simp) f.1 s⟩
  let mk : ∀ u : S → ℝ, IsBdd u → X := fun u hu ↦
    ⟨⟨u, memℓp_infty_iff.2 (by
      obtain ⟨C, hC⟩ := hu.2
      exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩)⟩, hu.1⟩
  let Φ : X → X := fun f ↦ mk (T f.1) (hT _ (hX f))
  have hΦ : ContractingWith ⟨γ, h0⟩ Φ := by
    refine ⟨by exact_mod_cast h1, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (mul_nonneg h0 (norm_nonneg _)) fun s ↦ ?_
    exact hc _ _ (hX f) (hX g) _ (fun s ↦ lp.norm_apply_le_norm (by simp) (f.1 - g.1) s) s
  refine ⟨(hΦ.fixedPoint Φ).1, hX _, ?_, fun u hu hTu ↦ ?_⟩
  · exact congrArg (fun f : X ↦ (f.1 : S → ℝ)) hΦ.fixedPoint_isFixedPt
  · have : Function.IsFixedPt Φ (mk u hu) := Subtype.ext (lp.ext hTu)
    exact congrArg (fun f : X ↦ (f.1 : S → ℝ)) (hΦ.fixedPoint_unique this)

end FisherRaoMDP
