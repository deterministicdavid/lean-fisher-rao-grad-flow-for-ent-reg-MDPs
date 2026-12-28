module

public import Mathlib

/-!
# Global solutions of ordinary differential equations in Banach spaces

`exists_global_of_bound`: if every solution of `u' = F(u)` started from `x₀` stays in a ball of
radius `L`, and `F` agrees on a larger ball with a bounded, globally Lipschitz field `G`, then
there is a solution on `[0, ∞)`.
-/

@[expose] public section

open Set Metric
open scoped NNReal Topology

namespace FisherRaoMDP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u' = F(u)` on `I`, with one-sided derivatives at the end points. -/
def IsSolution (F : E → E) (I : Set ℝ) (u : ℝ → E) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt u (F (u t)) I t

variable {F G : E → E} {B K : ℝ≥0} {u v : ℝ → E} {x₀ : E}

lemma IsSolution.mono {I J : Set ℝ} (h : IsSolution F I u) (hJ : J ⊆ I) : IsSolution F J u :=
  fun t ht ↦ (h t (hJ ht)).mono hJ

/-- Uniqueness, if the field is Lipschitz on a set which contains both solutions. -/
lemma IsSolution.eqOn {s : Set E} (hK : LipschitzOnWith K F s) {T : ℝ} (h0 : u 0 = v 0)
    (hu : IsSolution F (Icc 0 T) u) (hv : IsSolution F (Icc 0 T) v)
    (hus : ∀ t ∈ Icc 0 T, u t ∈ s) (hvs : ∀ t ∈ Icc 0 T, v t ∈ s) : EqOn u v (Icc 0 T) := by
  have aux : ∀ {w : ℝ → E}, IsSolution F (Icc 0 T) w →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt w (F (w t)) (Ici t) t := fun hw t ht ↦
    (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ s) (fun _ _ ↦ hK)
    (fun t ht ↦ (hu t ht).continuousWithinAt) (aux hu) (fun t ht ↦ hus t (Ico_subset_Icc_self ht))
    (fun t ht ↦ (hv t ht).continuousWithinAt) (aux hv) (fun t ht ↦ hvs t (Ico_subset_Icc_self ht))
    h0

variable [CompleteSpace E]

/-- A bounded, globally Lipschitz field has a solution on `[0, ∞)`. -/
theorem exists_solution_Ici (hB : ∀ x, ‖G x‖ ≤ B) (hK : LipschitzWith K G) (x₀ : E) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ IsSolution G (Ici 0) u := by
  have hex : ∀ T : ℝ≥0, ∃ u : ℝ → E, u 0 = x₀ ∧ IsSolution G (Icc 0 T) u := fun T ↦
    (IsPicardLindelof.of_time_independent (tmin := 0) (tmax := T) (t₀ := ⟨0, by simp⟩)
      (a := B * T) (r := 0) (fun x _ ↦ hB x) hK.lipschitzOnWith
      (by simp)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose U hU0 hU using fun n : ℕ ↦ hex n
  simp only [NNReal.coe_natCast] at hU
  have heq : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) n → U ⌈t⌉₊ t = U n t := fun n t ht ↦
    IsSolution.eqOn (s := univ) hK.lipschitzOnWith ((hU0 _).trans (hU0 _).symm)
      ((hU _).mono (Icc_subset_Icc_right (Nat.le_ceil t)))
      ((hU n).mono (Icc_subset_Icc_right ht.2)) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
      ⟨ht.1, le_rfl⟩
  refine ⟨fun t ↦ U ⌈t⌉₊ t, by simp [hU0], fun t ht ↦ ?_⟩
  have hlt : t < (⌈t⌉₊ + 1 : ℕ) := (Nat.le_ceil t).trans_lt (by push_cast; linarith)
  have hmem : Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)
  have htm : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) := ⟨ht, hlt.le⟩
  have h := (hU (⌈t⌉₊ + 1) t htm).mono_of_mem_nhdsWithin hmem
  simp only [heq _ t htm]
  exact h.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun r hr ↦ heq _ r hr) (heq _ t htm)

/-- Global existence from an a priori bound. The field `G` agrees with `F` on a ball which the
solution cannot leave. -/
theorem exists_global_of_bound {L L' : ℝ} (hL : L < L') (hB : ∀ x, ‖G x‖ ≤ B)
    (hK : LipschitzWith K G) (hFG : ∀ x, ‖x‖ ≤ L' → G x = F x)
    (hap : ∀ (T : ℝ) (u : ℝ → E), 0 ≤ T → u 0 = x₀ → IsSolution F (Icc 0 T) u → ‖u T‖ ≤ L) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ IsSolution F (Ici 0) u := by
  obtain ⟨u, h0, hu⟩ := exists_solution_Ici hB hK x₀
  have hc : ContinuousOn u (Ici 0) := fun t ht ↦ (hu t ht).continuousWithinAt
  suffices H : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, ‖u t‖ ≤ L' from
    ⟨u, h0, fun t ht ↦ hFG _ (H t ht t ⟨ht, le_rfl⟩) ▸ hu t ht⟩
  intro T hT
  have step : ∀ t, 0 ≤ t → (∀ r ∈ Icc 0 t, ‖u r‖ ≤ L') → ‖u t‖ ≤ L := fun t ht h ↦
    hap t u ht h0 fun r hr ↦ hFG _ (h r hr) ▸ (hu r hr.1).mono Icc_subset_Ici_self
  -- continuous induction on the set of times up to which `‖u‖ ≤ L'`
  let s : Set ℝ := {t | ∀ r ∈ Icc 0 t, ‖u r‖ ≤ L'}
  have hs : Icc 0 T ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · have hset : s ∩ Icc 0 T
          = Icc 0 T ∩ ⋂ r ∈ Icc (0 : ℝ) T, {t | ‖u (min r (max t 0))‖ ≤ L'} := by
        ext t
        simp only [mem_inter_iff, mem_iInter]
        constructor
        · rintro ⟨h, ht⟩
          exact ⟨ht, fun r hr ↦ h _ ⟨le_min hr.1 (le_max_right _ _),
            (min_le_right _ _).trans (max_eq_left ht.1).le⟩⟩
        · rintro ⟨ht, h⟩
          exact ⟨fun r hr ↦ by
            simpa [max_eq_left ht.1, hr.2] using h r ⟨hr.1, hr.2.trans ht.2⟩, ht⟩
      rw [hset]
      refine isClosed_Icc.inter (isClosed_biInter fun r hr ↦ ?_)
      refine isClosed_le (Continuous.norm ?_) continuous_const
      exact hc.comp_continuous (by fun_prop) fun t ↦ le_min hr.1 (le_max_right _ _)
    · intro r hr
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      have h1 := hap 0 u le_rfl h0 fun r _ ↦ by
        rw [Icc_self]; exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton
      rw [hr0]; linarith
    · rintro t ⟨hts, ht⟩ y hy
      have hlt : ‖u t‖ < L' := (step t ht.1 hts).trans_lt hL
      have hev : ∀ᶠ r in 𝓝[Ici 0] t, ‖u r‖ < L' := (hc t ht.1).norm.eventually (gt_mem_nhds hlt)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨min y (t + ε / 2), fun r hr ↦ ?_, lt_min hy (by linarith), min_le_left _ _⟩
      rcases le_total r t with h | h
      · exact hts r ⟨hr.1, h⟩
      · refine (hball ⟨?_, hr.1⟩ : ‖u r‖ < L').le
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        have := hr.2.trans (min_le_right _ _); linarith
  exact fun t ht ↦ hs (right_mem_Icc.2 hT) t ht

end FisherRaoMDP
