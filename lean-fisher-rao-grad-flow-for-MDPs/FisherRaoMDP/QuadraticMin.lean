module

public import Mathlib

/-!
# Regularised quadratic minimisation over a ball

Let `H` be a Hilbert space, `Φ : H → F` a bounded linear map into a normed space, `b` a bounded,
symmetric and positive semidefinite bilinear form on `F`, `q ∈ F` and `λ > 0`. This file studies the
minimiser of `w ↦ b(q - Φ w, q - Φ w) + λ ‖w‖²` over the ball `{‖w‖ ≤ R}`.

* `exists_isMinOn_quadLoss`: existence.
* `mul_norm_sub_le_of_isMinOn`: the dependence on `b`, `q`, `λ` and `R`. It takes the place of
  Lemmas 4.6 and 4.7 of the paper.
* `continuousOn_of_isMinOn`: the minimiser is continuous if the data are.
-/

@[expose] public section

open Set Metric
open scoped Topology InnerProductSpace

noncomputable section

namespace FisherRaoMDP

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- `b(q - Φ w, q - Φ w) + λ ‖w‖²`. -/
def quadLoss (b : F →L[ℝ] F →L[ℝ] ℝ) (Φ : H →L[ℝ] F) (q : F) (lam : ℝ) (w : H) : ℝ :=
  b (q - Φ w) (q - Φ w) + lam * ‖w‖ ^ 2

/-- `b` is symmetric and positive semidefinite. -/
structure IsPosSemidefForm (b : F →L[ℝ] F →L[ℝ] ℝ) : Prop where
  symm : ∀ u v, b u v = b v u
  nonneg : ∀ u, 0 ≤ b u u

variable {b b' : F →L[ℝ] F →L[ℝ] ℝ} {Φ : H →L[ℝ] F} {q q' : F} {lam lam' R R' : ℝ} {w w' : H}

lemma quadLoss_add (hb : IsPosSemidefForm b) (w u : H) : quadLoss b Φ q lam (w + u)
    = quadLoss b Φ q lam w + 2 * (-b (q - Φ w) (Φ u) + lam * ⟪w, u⟫_ℝ)
      + (b (Φ u) (Φ u) + lam * ‖u‖ ^ 2) := by
  have h : q - Φ (w + u) = (q - Φ w) - Φ u := by rw [map_add]; abel
  simp only [quadLoss, h, map_sub, _root_.sub_apply, norm_add_sq_real]
  linear_combination hb.symm q (Φ u) - hb.symm (Φ w) (Φ u)

lemma continuous_quadLoss : Continuous (quadLoss b Φ q lam) := by
  unfold quadLoss
  fun_prop

lemma quadLoss_nonneg (hb : IsPosSemidefForm b) (hlam : 0 ≤ lam) (w : H) :
    0 ≤ quadLoss b Φ q lam w :=
  add_nonneg (hb.nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- The minimum over a ball is attained. -/
theorem exists_isMinOn_quadLoss [CompleteSpace H] (hb : IsPosSemidefForm b) (hlam : 0 < lam)
    (hR : 0 ≤ R) (Φ : H →L[ℝ] F) (q : F) :
    ∃ w ∈ closedBall (0 : H) R, IsMinOn (quadLoss b Φ q lam) (closedBall 0 R) w := by
  set J := quadLoss b Φ q lam
  set K := closedBall (0 : H) R
  have h0 : (0 : H) ∈ K := mem_closedBall_self hR
  have hbdd : BddBelow (J '' K) := ⟨0, by rintro _ ⟨v, -, rfl⟩; exact quadLoss_nonneg hb hlam.le v⟩
  set m := sInf (J '' K)
  have hm : ∀ v ∈ K, m ≤ J v := fun v hv ↦ csInf_le hbdd ⟨v, hv, rfl⟩
  have hex : ∀ n : ℕ, ∃ v ∈ K, J v < m + 1 / (n + 1) := fun n ↦ by
    obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := exists_lt_of_csInf_lt (⟨_, 0, h0, rfl⟩ : (J '' K).Nonempty)
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / (n + 1)))
    exact ⟨v, hv, h⟩
  choose v hvK hv using hex
  -- the parallelogram law shows that a minimising sequence is a Cauchy sequence
  have key : ∀ x ∈ K, ∀ y ∈ K, lam * ‖x - y‖ ^ 2 ≤ 2 * (J x - m) + 2 * (J y - m) := by
    intro x hx y hy
    set z := (2⁻¹ : ℝ) • (x + y)
    set u := (2⁻¹ : ℝ) • (x - y)
    have hz : z ∈ K := by
      have := (convex_closedBall (0 : H) R) hx hy (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      rwa [← smul_add] at this
    have e1 : x = z + u := by simp only [z, u]; module
    have e2 : y = z + -u := by simp only [z, u]; module
    have h1 : J x = _ := (congrArg J e1).trans (quadLoss_add hb z u)
    have h2 : J y = _ := (congrArg J e2).trans (quadLoss_add hb z (-u))
    simp only [map_neg, _root_.neg_apply, inner_neg_right, norm_neg, neg_neg] at h2
    have h3 : ‖x - y‖ ^ 2 = 4 * ‖u‖ ^ 2 := by
      have : x - y = (2 : ℝ) • u := by simp only [u]; module
      rw [this, norm_smul]; norm_num; ring
    have h4 := hb.nonneg (Φ u)
    have h5 := hm z hz
    change m ≤ quadLoss b Φ q lam z at h5
    rw [h3]
    linarith
  have hcau : CauchySeq v := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ √(4 / lam * (1 / (N + 1))))
      (fun n k N hn hk ↦ ?_) ?_
    · rw [dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := key _ (hvK n) _ (hvK k)
      have h2 := hv n
      have h3 := hv k
      have h4 : 1 / ((n : ℝ) + 1) ≤ 1 / (N + 1) := by gcongr
      have h5 : 1 / ((k : ℝ) + 1) ≤ 1 / (N + 1) := by gcongr
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      linarith
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 / lam)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp this
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨w, isClosed_closedBall.mem_of_tendsto hw (.of_forall hvK), fun y hy ↦ ?_⟩
  refine le_trans ?_ (hm y hy)
  refine le_of_tendsto_of_tendsto ((continuous_quadLoss.tendsto w).comp hw) (b := Filter.atTop)
    (g := fun n : ℕ ↦ m + 1 / ((n : ℝ) + 1)) ?_ (.of_forall fun n ↦ (hv n).le)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m

/-- The first order condition. -/
lemma variational_inequality (hb : IsPosSemidefForm b) (hlam : 0 ≤ lam)
    (hw : w ∈ closedBall 0 R) (hmin : IsMinOn (quadLoss b Φ q lam) (closedBall 0 R) w) {v : H}
    (hv : v ∈ closedBall 0 R) : 0 ≤ -b (q - Φ w) (Φ (v - w)) + lam * ⟪w, v - w⟫_ℝ := by
  set d := -b (q - Φ w) (Φ (v - w)) + lam * ⟪w, v - w⟫_ℝ with hd
  set c := b (Φ (v - w)) (Φ (v - w)) + lam * ‖v - w‖ ^ 2 with hc
  have hc0 : 0 ≤ c := add_nonneg (hb.nonneg _) (mul_nonneg hlam (sq_nonneg _))
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ 2 * d + ε * c := fun ε h0 h1 ↦ by
    have hmem : w + ε • (v - w) ∈ closedBall (0 : H) R := by
      have := (convex_closedBall (0 : H) R) hw hv (sub_nonneg.2 h1) h0.le (by ring)
      convert this using 1
      module
    have h2 : quadLoss b Φ q lam w ≤ quadLoss b Φ q lam (w + ε • (v - w)) := hmin hmem
    rw [quadLoss_add hb] at h2
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at h2
    have h3 : 0 ≤ ε * (2 * d + ε * c) := by rw [hd, hc]; linarith
    exact nonneg_of_mul_nonneg_right h3 h0
  by_contra! h
  have h1 : 0 < -d / (c + 1) := by apply div_pos <;> linarith
  have h2 := key (min 1 (-d / (c + 1))) (lt_min one_pos h1) (min_le_left _ _)
  have h3 : min 1 (-d / (c + 1)) * c ≤ -d := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hc0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Dependence of the minimisers, rescaled to the unit ball, on the data. -/
theorem mul_norm_sub_le_of_isMinOn (hb : IsPosSemidefForm b) (hb' : IsPosSemidefForm b')
    (hlam : 0 < lam) (hlam' : 0 < lam') (hR : 0 < R) (hR' : 0 < R') (hw : w ∈ closedBall 0 R)
    (hmin : IsMinOn (quadLoss b Φ q lam) (closedBall 0 R) w) (hw' : w' ∈ closedBall 0 R')
    (hmin' : IsMinOn (quadLoss b' Φ q' lam') (closedBall 0 R') w') :
    lam * R * ‖R⁻¹ • w - R'⁻¹ • w'‖
      ≤ ‖R • b - R' • b'‖ * ‖Φ‖ ^ 2 + |lam * R - lam' * R'| + ‖b' q' - b q‖ * ‖Φ‖ := by
  set u := R⁻¹ • w with hu
  set u' := R'⁻¹ • w' with hu'
  set e := u' - u with he
  have ew : w = R • u := by rw [hu, smul_inv_smul₀ hR.ne']
  have ew' : w' = R' • u' := by rw [hu', smul_inv_smul₀ hR'.ne']
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_one₀ hR]
    simpa using hw
  have hun' : ‖u'‖ ≤ 1 := by
    rw [hu', norm_smul, norm_inv, Real.norm_of_nonneg hR'.le, inv_mul_le_one₀ hR']
    simpa using hw'
  have hmem : ∀ {r : ℝ} {x : H}, 0 < r → ‖x‖ ≤ 1 → r • x ∈ closedBall (0 : H) r := fun hr hx ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  have h1 := variational_inequality hb hlam.le hw hmin (hmem hR hun')
  have h2 := variational_inequality hb' hlam'.le hw' hmin' (hmem hR' hun)
  have e1 : R • u' - w = R • e := by rw [ew, he, smul_sub]
  have e2 : R' • u - w' = -(R' • e) := by rw [ew', he, smul_sub]; abel
  rw [e1, ew] at h1
  rw [e2, ew'] at h2
  simp only [map_smul, map_neg, map_sub, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, inner_smul_left, inner_smul_right, inner_neg_right,
    conj_trivial] at h1 h2
  -- divide the two inequalities by `R` and `R'`
  have h3 : 0 ≤ -(b q (Φ e) - R * b (Φ u) (Φ e)) + lam * (R * ⟪u, e⟫_ℝ) :=
    nonneg_of_mul_nonneg_right (by linarith) hR
  have h4 : 0 ≤ (b' q' (Φ e) - R' * b' (Φ u') (Φ e)) - lam' * (R' * ⟪u', e⟫_ℝ) :=
    nonneg_of_mul_nonneg_right (by linarith) hR'
  have e3 : b (Φ u) (Φ e) = b (Φ u') (Φ e) - b (Φ e) (Φ e) := by
    have : Φ u = Φ u' - Φ e := by rw [he, map_sub]; abel
    rw [this, map_sub, _root_.sub_apply]
  have e4 : ⟪u, e⟫_ℝ = ⟪u', e⟫_ℝ - ‖e‖ ^ 2 := by
    have : u = u' - e := by rw [he]; abel
    nth_rw 1 [this]
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [e3] at h3
  rw [e4] at h3
  have hΦe : ‖Φ e‖ ≤ ‖Φ‖ * ‖e‖ := Φ.le_opNorm e
  have hΦu : ‖Φ u'‖ ≤ ‖Φ‖ := (Φ.le_opNorm u').trans (mul_le_of_le_one_right (norm_nonneg _) hun')
  have h5 : (R • b - R' • b') (Φ u') (Φ e) ≤ ‖R • b - R' • b'‖ * ‖Φ‖ ^ 2 * ‖e‖ := by
    refine (le_abs_self _).trans (((R • b - R' • b').le_opNorm₂ _ _).trans ?_)
    calc _ ≤ ‖R • b - R' • b'‖ * ‖Φ‖ * (‖Φ‖ * ‖e‖) := by gcongr
      _ = _ := by ring
  have h6 : (lam * R - lam' * R') * ⟪u', e⟫_ℝ ≤ |lam * R - lam' * R'| * ‖e‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) hun'
  have h7 : (b' q' - b q) (Φ e) ≤ ‖b' q' - b q‖ * ‖Φ‖ * ‖e‖ := by
    refine (le_abs_self _).trans (((b' q' - b q).le_opNorm _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hΦe (norm_nonneg _)
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul] at h5 h7
  have h8 := mul_nonneg hR.le (hb.nonneg (Φ e))
  have h9 : lam * R * ‖e‖ * ‖e‖
      ≤ (‖R • b - R' • b'‖ * ‖Φ‖ ^ 2 + |lam * R - lam' * R'| + ‖b' q' - b q‖ * ‖Φ‖) * ‖e‖ := by
    nlinarith
  rw [← norm_neg, neg_sub, ← he]
  rcases (norm_nonneg e).eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · exact le_of_mul_le_mul_right h9 h

private lemma norm_sub_self' {E : Type*} [SeminormedAddCommGroup E] (x : E) : ‖x - x‖ = 0 := by
  rw [sub_self, norm_zero]

private lemma norm_smul_sub_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (hr : 0 ≤ r) (x y : E) : ‖r • x - r • y‖ = r * ‖x - y‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr]

private lemma tendsto_norm_sub {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} {I : Set ℝ}
    {t : ℝ} (hf : ContinuousWithinAt f I t) :
    Filter.Tendsto (fun r ↦ ‖f t - f r‖) (𝓝[I] t) (𝓝 0) := by
  simpa using (tendsto_const_nhds.sub hf).norm (a := f t - f t)

/-- The minimiser is unique. -/
lemma eq_of_isMinOn (hb : IsPosSemidefForm b) (hlam : 0 < lam) (hR : 0 < R)
    (hw : w ∈ closedBall 0 R) (hmin : IsMinOn (quadLoss b Φ q lam) (closedBall 0 R) w)
    (hw' : w' ∈ closedBall 0 R) (hmin' : IsMinOn (quadLoss b Φ q lam) (closedBall 0 R) w') :
    w = w' := by
  have h := mul_norm_sub_le_of_isMinOn hb hb hlam hlam hR hR hw hmin hw' hmin'
  have e : ‖R • b - R • b‖ = 0 := norm_sub_self' (E := F →L[ℝ] F →L[ℝ] ℝ) _
  rw [e, norm_sub_self', sub_self, abs_zero, zero_mul, zero_mul, add_zero, add_zero,
    ← smul_sub, norm_smul, ← mul_assoc] at h
  have h1 : 0 < lam * R * ‖R⁻¹‖ := mul_pos (mul_pos hlam hR) (norm_pos_iff.2 (inv_ne_zero hR.ne'))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h h1))

/-- For fixed `λ` and `R`, the minimiser is Lipschitz in `b` and `b q`. -/
lemma mul_norm_sub_le_of_isMinOn' (hb : IsPosSemidefForm b) (hb' : IsPosSemidefForm b')
    (hlam : 0 < lam) (hR : 0 < R) (hw : w ∈ closedBall 0 R)
    (hmin : IsMinOn (quadLoss b Φ q lam) (closedBall 0 R) w) (hw' : w' ∈ closedBall 0 R)
    (hmin' : IsMinOn (quadLoss b' Φ q' lam) (closedBall 0 R) w') :
    lam * ‖w - w'‖ ≤ R * ‖b - b'‖ * ‖Φ‖ ^ 2 + ‖b' q' - b q‖ * ‖Φ‖ := by
  have h := mul_norm_sub_le_of_isMinOn hb hb' hlam hlam hR hR hw hmin hw' hmin'
  have e : ‖R • b - R • b'‖ = R * ‖b - b'‖ :=
    norm_smul_sub_smul (E := F →L[ℝ] F →L[ℝ] ℝ) hR.le _ _
  rwa [sub_self, abs_zero, add_zero, e, norm_smul_sub_smul (inv_nonneg.2 hR.le), mul_assoc lam,
    mul_inv_cancel_left₀ hR.ne'] at h

/-- If the data depend continuously on a parameter, then so does the minimiser. -/
theorem continuousOn_of_isMinOn {I : Set ℝ} {b : ℝ → F →L[ℝ] F →L[ℝ] ℝ} {q : ℝ → F}
    {lam R : ℝ → ℝ} {w : ℝ → H} (hbc : ContinuousOn b I) (hqc : ContinuousOn q I)
    (hlc : ContinuousOn lam I) (hRc : ContinuousOn R I) (hb : ∀ t ∈ I, IsPosSemidefForm (b t))
    (hlam : ∀ t ∈ I, 0 < lam t) (hR : ∀ t ∈ I, 0 < R t) (hw : ∀ t ∈ I, w t ∈ closedBall 0 (R t))
    (hmin : ∀ t ∈ I, IsMinOn (quadLoss (b t) Φ (q t) (lam t)) (closedBall 0 (R t)) (w t)) :
    ContinuousOn w I := by
  have hu : ContinuousOn (fun t ↦ (R t)⁻¹ • w t) I := fun t ht ↦ by
    have h0 : Filter.Tendsto (fun r ↦ (lam t * R t)⁻¹ * (‖R t • b t - R r • b r‖ * ‖Φ‖ ^ 2
        + |lam t * R t - lam r * R r| + ‖b r (q r) - b t (q t)‖ * ‖Φ‖)) (𝓝[I] t) (𝓝 0) := by
      have h1 := tendsto_norm_sub (E := F →L[ℝ] F →L[ℝ] ℝ) ((hRc.smul hbc) t ht)
      have h2 := tendsto_norm_sub ((hlc.mul hRc) t ht)
      have h3 := tendsto_norm_sub ((hbc.clm_apply hqc) t ht)
      have h4 := (((h1.mul_const (‖Φ‖ ^ 2)).add h2).add
        (h3.mul_const ‖Φ‖)).const_mul (lam t * R t)⁻¹
      simp only [zero_mul, add_zero, mul_zero] at h4
      refine h4.congr fun r ↦ ?_
      rw [norm_sub_rev (b t (q t))]
      rfl
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      ?_ h0)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h1 := mul_norm_sub_le_of_isMinOn (hb t ht) (hb r hr) (hlam t ht) (hlam r hr) (hR t ht)
      (hR r hr) (hw t ht) (hmin t ht) (hw r hr) (hmin r hr)
    rw [norm_sub_rev, ← div_eq_inv_mul, le_div_iff₀ (mul_pos (hlam t ht) (hR t ht)), mul_comm]
    exact h1
  refine (hRc.smul hu).congr fun t ht ↦ ?_
  rw [Pi.smul_apply', smul_inv_smul₀ (hR t ht).ne']

end FisherRaoMDP
