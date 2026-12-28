module

public import FisherRaoMDP.PerformanceDifference

/-!
# The Banach space `B_b(X)`

`Bb X` is the Banach space of bounded measurable functions `X → ℝ` with the supremum norm, realised
as the closed subspace of measurable elements of Mathlib's `ℓ^∞(X)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace FisherRaoMDP

variable (X : Type*) [MeasurableSpace X]

/-- The measurable elements of `ℓ^∞(X)`. -/
def bbSubmodule : Submodule ℝ (lp (fun _ : X ↦ ℝ) ∞) where
  carrier := {f | Measurable (f : X → ℝ)}
  add_mem' hf hg := by simpa using Measurable.add hf hg
  zero_mem' := by simpa using (measurable_zero : Measurable (0 : X → ℝ))
  smul_mem' c f hf := by simpa using Measurable.const_smul hf c

/-- The space `B_b(X)` of bounded measurable functions with the supremum norm. -/
def Bb : Type _ := bbSubmodule X

variable {X}

namespace Bb

instance : NormedAddCommGroup (Bb X) := inferInstanceAs (NormedAddCommGroup (bbSubmodule X))

instance : NormedSpace ℝ (Bb X) := inferInstanceAs (NormedSpace ℝ (bbSubmodule X))

instance : CompleteSpace (Bb X) := by
  refine IsClosed.completeSpace_coe (s := (bbSubmodule X : Set (lp (fun _ : X ↦ ℝ) ∞))) (hs := ?_)
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  obtain ⟨F, hF, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun s ↦ ?_)
  exact ((lp.evalCLM ℝ (fun _ : X ↦ ℝ) ∞ s).continuous.tendsto f).comp hlim

instance : FunLike (Bb X) X ℝ where
  coe f := (f.1 : X → ℝ)
  coe_injective _ _ h := Subtype.ext (lp.ext h)

@[ext] lemma ext {f g : Bb X} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] lemma add_apply (f g : Bb X) (x : X) : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply (f g : Bb X) (x : X) : (f - g) x = f x - g x := rfl
@[simp] lemma neg_apply (f : Bb X) (x : X) : (-f) x = -f x := rfl
@[simp] lemma smul_apply (r : ℝ) (f : Bb X) (x : X) : (r • f) x = r * f x := rfl
@[simp] lemma zero_apply (x : X) : (0 : Bb X) x = 0 := rfl

lemma abs_apply_le (f : Bb X) (x : X) : |f x| ≤ ‖f‖ := lp.norm_apply_le_norm (by simp) f.1 x

lemma norm_le {f : Bb X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C) : ‖f‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

lemma isBdd (f : Bb X) : IsBdd f := ⟨f.2, ‖f‖, f.abs_apply_le⟩

/-- A bounded measurable function as an element of `B_b(X)`. -/
def mk (f : X → ℝ) (hf : IsBdd f) : Bb X :=
  ⟨⟨f, memℓp_infty_iff.2 (by
    obtain ⟨C, hC⟩ := hf.2; exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩)⟩, hf.1⟩

@[simp] lemma mk_apply (f : X → ℝ) (hf : IsBdd f) (x : X) : mk f hf x = f x := rfl

/-- Evaluation at a point is a continuous linear functional. -/
def evalCLM (x : X) : Bb X →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun f := f x, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
    fun f ↦ by rw [one_mul]; exact f.abs_apply_le x

@[simp] lemma evalCLM_apply (x : X) (f : Bb X) : evalCLM x f = f x := rfl

end Bb

end FisherRaoMDP
