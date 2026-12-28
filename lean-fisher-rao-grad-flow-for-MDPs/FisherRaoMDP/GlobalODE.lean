module

public import Mathlib

/-!
# Global solutions of ordinary differential equations in Banach spaces

`exists_global_of_bound`: if every solution of `u' = F(u)` started from `x₀` stays in a ball of
radius `L`, and `F` agrees on a larger ball with a bounded, globally Lipschitz field `G`, then
there is a solution on `[0, ∞)`.

`exists_solution_damped`: solutions of `u' = -(f(t, u) + τ u)` on `[0, ∞)`, for a field `f` which is
bounded for each `t` and Lipschitz on bounded sets.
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

/-- Solutions of `u' = f(t, u)` on the intervals `[0, T]` give a solution on `[0, ∞)`, if they are
unique. -/
theorem exists_Ici_of_forall_Icc {f : ℝ → E → E}
    (hex : ∀ T : ℝ≥0, ∃ u : ℝ → E, u 0 = x₀ ∧
      ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt u (f t (u t)) (Icc 0 T) t)
    (huniq : ∀ (T : ℝ) (u v : ℝ → E), u 0 = v 0 →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u (f t (u t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt v (f t (v t)) (Icc 0 T) t) → EqOn u v (Icc 0 T)) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ ∀ t ∈ Ici 0, HasDerivWithinAt u (f t (u t)) (Ici 0) t := by
  choose U hU0 hU using fun n : ℕ ↦ hex n
  simp only [NNReal.coe_natCast] at hU
  have heq : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) n → U ⌈t⌉₊ t = U n t := fun n t ht ↦
    huniq t _ _ ((hU0 _).trans (hU0 _).symm)
      (fun r hr ↦ (hU _ r ⟨hr.1, hr.2.trans (Nat.le_ceil t)⟩).mono
        (Icc_subset_Icc_right (Nat.le_ceil t)))
      (fun r hr ↦ (hU n r ⟨hr.1, hr.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩
  refine ⟨fun t ↦ U ⌈t⌉₊ t, by simp [hU0], fun t ht ↦ ?_⟩
  have hlt : t < (⌈t⌉₊ + 1 : ℕ) := (Nat.le_ceil t).trans_lt (by push_cast; linarith)
  have hmem : Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)
  have htm : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) := ⟨ht, hlt.le⟩
  have h := (hU (⌈t⌉₊ + 1) t htm).mono_of_mem_nhdsWithin hmem
  simp only [heq _ t htm]
  exact h.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun r hr ↦ heq _ r hr) (heq _ t htm)

variable [CompleteSpace E]

/-- A bounded, globally Lipschitz field has a solution on `[0, ∞)`. -/
theorem exists_solution_Ici (hB : ∀ x, ‖G x‖ ≤ B) (hK : LipschitzWith K G) (x₀ : E) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ IsSolution G (Ici 0) u := by
  refine exists_Ici_of_forall_Icc (f := fun _ ↦ G) (fun T ↦
    (IsPicardLindelof.of_time_independent (tmin := 0) (tmax := T) (t₀ := ⟨0, by simp⟩)
      (a := B * T) (r := 0) (fun x _ ↦ hB x) hK.lipschitzOnWith
      (by simp)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀) fun T u v h0 hu hv ↦ ?_
  exact IsSolution.eqOn (s := univ) hK.lipschitzOnWith h0 hu hv (fun _ _ ↦ mem_univ _)
    fun _ _ ↦ mem_univ _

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

/-! ### Damped equations with a bounded field -/

section Damped

variable {f : ℝ → E → E} {τ : ℝ}

omit [CompleteSpace E] in
/-- Uniqueness for `u' = -(f(t, u) + τ u)`, if `f` is Lipschitz on bounded sets. -/
theorem eqOn_of_damped {T : ℝ}
    (hL : ∀ L : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (f t) (closedBall 0 L))
    (h0 : u 0 = v 0)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-(f t (u t) + τ • u t)) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (-(f t (v t) + τ • v t)) (Icc 0 T) t) :
    EqOn u v (Icc 0 T) := by
  have hcu : ContinuousOn u (Icc 0 T) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hcv : ContinuousOn v (Icc 0 T) := fun t ht ↦ (hv t ht).continuousWithinAt
  obtain ⟨L₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcu
  obtain ⟨L₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcv
  obtain ⟨K, hK⟩ := hL (max L₁ L₂)
  have hK' : ∀ t ∈ Ico 0 T, LipschitzOnWith (K + ‖τ‖₊) (fun x ↦ -(f t x + τ • x))
      (closedBall 0 (max L₁ L₂)) := fun t ht ↦
    ((hK t (Ico_subset_Icc_self ht)).add (lipschitzWith_smul τ).lipschitzOnWith).neg
  have aux : ∀ {w : ℝ → E},
      (∀ t ∈ Icc 0 T, HasDerivWithinAt w (-(f t (w t) + τ • w t)) (Icc 0 T) t) →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt w (-(f t (w t) + τ • w t)) (Ici t) t := fun hw t ht ↦
    (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t x ↦ -(f t x + τ • x))
    (s := fun _ ↦ closedBall 0 (max L₁ L₂)) hK' hcu (aux hu)
    (fun t ht ↦ mem_closedBall_zero_iff.2 ((h₁ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
    hcv (aux hv)
    (fun t ht ↦ mem_closedBall_zero_iff.2
      ((h₂ t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)))
    h0

/-- `u' = -(f(t, u) + τ u)` has a solution on `[0, ∞)`, if `f` is Lipschitz on bounded sets,
continuous in time, and bounded by a continuous function of time. -/
theorem exists_solution_damped {R : ℝ → ℝ} (hR : ContinuousOn R (Ici 0))
    (hfR : ∀ t ∈ Ici (0 : ℝ), ∀ x, ‖f t x‖ ≤ R t) (hc : ∀ x, ContinuousOn (f · x) (Ici 0))
    (hL : ∀ T L : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (f t) (closedBall 0 L)) (x₀ : E) :
    ∃ u : ℝ → E, u 0 = x₀ ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt u (-(f t (u t) + τ • u t)) (Ici 0) t := by
  refine exists_Ici_of_forall_Icc (f := fun t x ↦ -(f t x + τ • x)) (fun T ↦ ?_)
    fun T u v h0 hu hv ↦ eqOn_of_damped (hL T) h0 hu hv
  -- `x(t) = exp(τ t) u(t)` solves an equation with a bounded field
  set g : ℝ → E → E := fun t x ↦ -(Real.exp (τ * t) • f t (Real.exp (-(τ * t)) • x)) with hg
  have hsub : Icc 0 (T : ℝ) ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t ↦ Real.exp (τ * t) * R t) (s := Icc 0 (T : ℝ))
    ((by fun_prop : Continuous fun t ↦ Real.exp (τ * t)).continuousOn.mul (hR.mono hsub))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t ↦ Real.exp (-(τ * t))) (s := Icc 0 (T : ℝ)) (by fun_prop)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, T.2⟩)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, T.2⟩)
  lift B to ℝ≥0 using hB0
  set a : ℝ≥0 := B * T with ha
  obtain ⟨K, hK⟩ := hL T (D * (‖x₀‖ + a))
  have hmaps : ∀ t ∈ Icc 0 (T : ℝ), ∀ x ∈ closedBall x₀ (a : ℝ),
      Real.exp (-(τ * t)) • x ∈ closedBall (0 : E) (D * (‖x₀‖ + a)) := fun t ht x hx ↦ by
    rw [mem_closedBall_zero_iff, norm_smul]
    have h1 : ‖x‖ ≤ ‖x₀‖ + a := norm_le_norm_add_const_of_dist_le hx
    exact mul_le_mul (hD t ht) h1 (norm_nonneg _) hD0
  have hPL : IsPicardLindelof g (tmin := 0) (tmax := T) ⟨0, by simp⟩ x₀ a 0 B K := by
    refine ⟨fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_, fun x hx ↦ ?_,
      fun t ht x _ ↦ ?_, by simp [ha]⟩
    · have h1 := (hK t ht).dist_le_mul _ (hmaps t ht x hx) _ (hmaps t ht y hy)
      rw [dist_smul₀, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      rw [hg, dist_neg_neg, dist_smul₀, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
      have h2 : Real.exp (τ * t) * Real.exp (-(τ * t)) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (K * dist x y) * h2
    · have h1 := continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun p : ℝ × E ↦ f p.1 p.2) K
        (s := Icc 0 (T : ℝ)) (t := closedBall 0 (D * (‖x₀‖ + a))) hK fun y _ ↦ (hc y).mono hsub
      have h2 : ContinuousOn (fun t ↦ f t (Real.exp (-(τ * t)) • x)) (Icc 0 T) :=
        h1.comp (f := fun t ↦ (t, Real.exp (-(τ * t)) • x)) (by fun_prop)
          fun t ht ↦ ⟨ht, hmaps t ht x hx⟩
      exact ((by fun_prop : Continuous fun t ↦ Real.exp (τ * t)).continuousOn.smul h2).neg
    · rw [hg, norm_neg, norm_smul]
      refine le_trans ?_ (hB t ht)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hfR t ht.1 _).trans (le_abs_self _)) (norm_nonneg _)
  obtain ⟨x, h0, hx⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨fun t ↦ Real.exp (-(τ * t)) • x t, by simpa using h0, fun t ht ↦ ?_⟩
  have h1 : HasDerivWithinAt (fun t ↦ Real.exp (-(τ * t))) (Real.exp (-(τ * t)) * -τ)
      (Icc 0 T) t := by
    simpa using (((hasDerivAt_id t).const_mul τ).neg.exp).hasDerivWithinAt
  refine (h1.smul (hx t ht)).congr_deriv ?_
  have h2 : Real.exp (-(τ * t)) * Real.exp (τ * t) = 1 := by rw [← Real.exp_add]; simp
  simp only [hg, smul_neg, smul_smul, h2, one_smul]
  module

end Damped

end FisherRaoMDP
