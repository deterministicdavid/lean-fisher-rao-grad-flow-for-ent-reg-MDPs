module

public import Mathlib

/-!
# Pinsker's inequality

`tvDist_sq_le_klDiv`: `‖μ - ν‖² ≤ 2 KL(μ | ν)` for probability measures `μ` and `ν`, where
`‖μ - ν‖ = MeasureTheory.tvDist μ ν` is the total variation norm.

The proof integrates the inequality `3 (x - 1)² ≤ (4 + 2 x) (x log x + 1 - x)` for `x ≥ 0`.
-/

@[expose] public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace FisherRaoMDP

/-- The pointwise inequality behind Pinsker's inequality. -/
lemma three_mul_sq_le_klFun {x : ℝ} (hx : 0 ≤ x) : 3 * (x - 1) ^ 2 ≤ (4 + 2 * x) * klFun x := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num [klFun]
  let k : ℝ → ℝ := fun x ↦ 2 * klFun x + (4 + 2 * x) * log x - 6 * (x - 1)
  let h : ℝ → ℝ := fun x ↦ (4 + 2 * x) * klFun x - 3 * (x - 1) ^ 2
  have dk : ∀ x, 0 < x → HasDerivAt k (4 * (log x + 1 / x - 1)) x := fun x hx ↦ by
    have := (((hasDerivAt_klFun hx.ne').const_mul 2).add
      ((((hasDerivAt_id x).const_mul 2).const_add 4).mul (hasDerivAt_log hx.ne'))).sub
      (((hasDerivAt_id x).sub_const 1).const_mul 6)
    refine HasDerivAt.congr_deriv (f := k) this ?_
    simp only [id]; field_simp; ring
  have dh : ∀ x, 0 < x → HasDerivAt h (k x) x := fun x hx ↦ by
    have := ((((hasDerivAt_id x).const_mul 2).const_add 4).mul (hasDerivAt_klFun hx.ne')).sub
      ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3)
    refine HasDerivAt.congr_deriv (f := h) this ?_
    simp only [id, k]; push_cast; ring
  have hk : MonotoneOn k (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (dk x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (dk x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      have hx : 0 < x := interior_subset hx
      rw [(dk x hx).deriv]
      have := one_sub_inv_le_log_of_pos hx
      rw [one_div]; linarith
  have k1 : k 1 = 0 := by simp [k, klFun_one]
  have h1 : h 1 = 0 := by simp [h, klFun_one]
  suffices 0 ≤ h x by simpa [h] using this
  rcases le_total x 1 with hx1 | hx1
  · have : AntitoneOn h (Ioc 0 1) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun x hx ↦ (dh x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (dh x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx := interior_subset hx
        rw [(dh x hx.1).deriv, ← k1]
        exact hk hx.1 (mem_Ioi.2 one_pos) hx.2
    rw [← h1]; exact this ⟨hx, hx1⟩ ⟨one_pos, le_rfl⟩ hx1
  · have : MonotoneOn h (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx ↦ (dh x (one_pos.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (dh x (one_pos.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx : 1 ≤ x := interior_subset hx
        rw [(dh x (one_pos.trans_le hx)).deriv, ← k1]
        exact hk (mem_Ioi.2 one_pos) (mem_Ioi.2 (one_pos.trans_le hx)) hx
    rw [← h1]; exact this (mem_Ici.2 le_rfl) hx1 hx1

/-- **Pinsker's inequality** `‖μ - ν‖² ≤ 2 KL(μ | ν)`, for the total variation norm of the signed measure
`μ - ν`, whose values lie in `[0, 2]`. -/
theorem tvDist_sq_le_klDiv {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : klDiv μ ν ≠ ∞) :
    tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  rw [toReal_klDiv_eq_integral_klFun hac]
  set p : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal with hp
  have ip : Integrable p ν := Measure.integrable_toReal_rnDeriv
  have ik : Integrable (fun x ↦ klFun (p x)) ν := (integrable_klFun_rnDeriv_iff hac).2 hint
  have hT : tvDist μ ν = ∫ x, |1 - p x| ∂ν := tvDist_eq_integral_abs_rnDeriv_of_ac hac
  have p1 : ∫ x, p x ∂ν = 1 := by
    simpa using Measure.integral_toReal_rnDeriv hac
  rcases (tvDist_nonneg (μ := μ) (ν := ν)).eq_or_lt with h0 | h0
  · have : 0 ≤ ∫ x, klFun (p x) ∂ν := integral_nonneg fun x ↦ klFun_nonneg ENNReal.toReal_nonneg
    rw [← h0]; linarith
  set T := tvDist μ ν
  -- `|1 - p| ≤ (T/2) (4 + 2p)/6 + klFun p / T`
  have key : ∀ x, |1 - p x| ≤ T / 12 * (4 + 2 * p x) + klFun (p x) / T := fun x ↦ by
    have hpx : 0 ≤ p x := ENNReal.toReal_nonneg
    have h1 := three_mul_sq_le_klFun hpx
    have h2 : 0 < 4 + 2 * p x := by linarith
    have h3 : 3 * (p x - 1) ^ 2 / (4 + 2 * p x) ≤ klFun (p x) := by
      rw [div_le_iff₀ h2]; linarith
    have h4 : |1 - p x| ≤ T / 12 * (4 + 2 * p x) + 3 * (p x - 1) ^ 2 / (4 + 2 * p x) / T := by
      rw [← sq_abs (p x - 1), abs_sub_comm (p x) 1]
      generalize |1 - p x| = y
      rw [← sub_nonneg]
      have : T / 12 * (4 + 2 * p x) + 3 * y ^ 2 / (4 + 2 * p x) / T - y
          = (T * (4 + 2 * p x) - 6 * y) ^ 2 / (12 * T * (4 + 2 * p x)) := by
        field_simp; ring
      rw [this]; positivity
    exact h4.trans (by gcongr)
  have := integral_mono (((integrable_const (1 : ℝ)).sub ip).abs)
    ((((integrable_const 4).add (ip.const_mul 2)).const_mul (T / 12)).add (ik.div_const T)) key
  simp only [Pi.add_apply, Pi.sub_apply] at this
  have i1 : Integrable (fun x ↦ 4 + 2 * p x) ν := (integrable_const 4).add (ip.const_mul 2)
  have e1 : ∫ x, (4 + 2 * p x) ∂ν = 6 := by
    rw [integral_add (integrable_const 4) (ip.const_mul 2), integral_const_mul, p1]; norm_num
  rw [← hT, integral_add (i1.const_mul (T / 12)) (ik.div_const T), integral_const_mul, e1,
    integral_div] at this
  have h5 : T / 2 ≤ (∫ x, klFun (p x) ∂ν) / T := by linarith
  rw [le_div_iff₀ h0] at h5
  nlinarith

end FisherRaoMDP
