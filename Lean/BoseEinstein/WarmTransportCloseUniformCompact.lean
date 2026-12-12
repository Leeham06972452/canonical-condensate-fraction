import BoseEinstein.WarmTransportClosePositionEffect

/-! Close Cartesian pairs disappear uniformly on compact local Gibbs states. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

noncomputable section

private abbrev Coordinate := Fin 3 → ℝ

/-- A decreasing positive comparison scale for the local pair effects. -/
def warmTransportCloseThreshold (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem warmTransportCloseThreshold_pos (n : ℕ) : 0 < warmTransportCloseThreshold n := by
  unfold warmTransportCloseThreshold
  positivity

private theorem tendsto_warmTransportCloseThreshold : Tendsto warmTransportCloseThreshold atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) at h
  change Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using h

private theorem ae_unequal_cartesianCoordinates (Q : Set Coordinate) (n : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure Coordinate).restrict Q),
      ∀ i j : Fin n, i ≠ j → y i ≠ y j := by
  cases n with
  | zero => exact Eventually.of_forall (fun _ i ↦ Fin.elim0 i)
  | succ n =>
    let μ := (volume : Measure Coordinate).restrict Q
    let ν := Measure.pi fun _ : Fin n ↦ μ
    change ∀ᵐ y ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ), ∀ i j, i ≠ j → y i ≠ y j
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : i = j
    · simp only [h, ne_eq, not_true_eq_false, false_implies, eventually_true]
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (show j ≠ i from Ne.symm h)
    subst j
    let R := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Coordinate) i
    have hR : MeasurePreserving R (Measure.pi fun _ : Fin (n + 1) ↦ μ) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ ↦ μ) i
    let E : Set (Coordinate × (Fin n → Coordinate)) := {p | p.1 = p.2 k}
    have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    have hNull : (μ.prod ν) E = 0 := by
      rw [Measure.prod_apply_symm hE]
      have hSection (y : Fin n → Coordinate) : (fun x ↦ (x, y)) ⁻¹' E = {y k} := by
        ext x
        rfl
      simp only [hSection, measure_singleton, lintegral_zero]
    have hAE : ∀ᵐ p ∂μ.prod ν, p.1 ≠ p.2 k := ae_iff.mpr (by simpa only [ne_eq, not_not] using hNull)
    filter_upwards [hR.quasiMeasurePreserving.ae hAE] with y hy _
    exact hy

private theorem tendsto_warmTransportPositionClose_norm_sq (Q : Set Coordinate) (n : ℕ)
    (f : CartesianCutSector Q n) :
    Tendsto (fun j ↦ ‖warmTransportPositionEffect
      (measurableSet_warmTransportCartesianCloseSet n (warmTransportCloseThreshold j)) f‖ ^ 2) atTop (𝓝 0) := by
  let E (j : ℕ) := warmTransportCartesianCloseSet n (warmTransportCloseThreshold j)
  let g (y : Fin n → Coordinate) := ‖f y‖ ^ 2
  let μ := Measure.pi fun _ : Fin n ↦ (volume : Measure Coordinate).restrict Q
  have hg : Integrable g μ := (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_warmTransportCartesianCloseSet n _
  have hNorm (j : ℕ) : ‖warmTransportPositionEffect (hE j) f‖ ^ 2 = ∫ x, (E j).indicator g x ∂μ := by
    rw [norm_sq_warmTransportPositionEffect, integral_indicator (hE j)]
  simp_rw [hNorm]
  rw [← integral_zero (Fin n → Coordinate) ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence g (fun j ↦ (hg.indicator (hE j)).aestronglyMeasurable)
    hg (fun j ↦ Eventually.of_forall fun y ↦ ?_) ?_
  · by_cases h : y ∈ E j <;> simp [h, g]
  · filter_upwards [ae_unequal_cartesianCoordinates Q n] with y hy
    have hSmall : ∀ᶠ j : ℕ in atTop, ∀ i k : Fin n, i ≠ k →
        warmTransportCloseThreshold j < dist (y i) (y k) := by
      rw [eventually_all, forall_congr' (fun _ ↦ eventually_all)]
      intro i k
      by_cases h : i = k
      · exact Eventually.of_forall (fun _ hh ↦ (hh h).elim)
      · exact (tendsto_warmTransportCloseThreshold.eventually_lt_const (dist_pos.mpr (hy i k h))).mono
          (fun _ hlt _ ↦ hlt)
    have hZero : (fun j ↦ (E j).indicator g y) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hSmall] with j hj
      refine indicator_of_notMem ?_ _
      rintro ⟨i, k, hn, hd⟩
      exact (hj i k hn).not_ge hd
    exact tendsto_const_nhds.congr' hZero.symm

private theorem tendsto_closeEffect_apply_norm_sq (Q : Set Coordinate) (f : CartesianCutFock Q) :
    Tendsto (fun j ↦ ‖warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j) f‖ ^ 2)
      atTop (𝓝 0) := by
  let F j := warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j) f
  have hEq (j : ℕ) : ‖F j‖ ^ 2 = ∑' n, ‖F j n‖ ^ 2 := (hilbertSum_hasSum_norm_sq (F j)).tsum_eq.symm
  simp_rw [show ∀ j, warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j) f = F j from fun _ ↦ rfl, hEq]
  have h := tendsto_tsum_of_dominated_convergence (hilbertSum_hasSum_norm_sq f).summable
    (g := fun _ ↦ (0 : ℝ)) (fun n ↦ tendsto_warmTransportPositionClose_norm_sq Q n (f n))
    (Eventually.of_forall fun j n ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      change ‖warmTransportPositionEffect
        (measurableSet_warmTransportCartesianCloseSet n (warmTransportCloseThreshold j)) (f n)‖ ≤ ‖f n‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_warmTransportPositionEffect_le _)))
  change Tendsto (fun j ↦ ∑' n, ‖warmTransportPositionEffect
    (measurableSet_warmTransportCartesianCloseSet n (warmTransportCloseThreshold j)) (f n)‖ ^ 2) atTop (𝓝 0)
  simpa only [tsum_zero] using h

private theorem tendsto_vectorExpectation_closeEffect (Q : Set Coordinate) (f : CartesianCutFock Q) :
    Tendsto (fun j ↦ vectorExpectation f (warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j)))
      atTop (𝓝 0) := by
  let F j := warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j) f
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_closeEffect_apply_norm_sq Q f)
  have hNorm : Tendsto (fun j ↦ ‖F j‖) atTop (𝓝 0) := by
    change Tendsto (fun j ↦ Real.sqrt (‖F j‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hRoot
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hRoot
  change Tendsto (fun j ↦ ⟪f, F j⟫_ℂ) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_inner_le_norm _ _) ?_
  simpa only [mul_zero] using hNorm.const_mul ‖f‖

private theorem norm_expectation_closeEffect_le (Q : Set Coordinate) (s : ℝ)
    (η : LocalExpectation (CartesianCutFock Q)) : ‖η (warmTransportCartesianCloseEffect Q s)‖ ≤ ‖η‖ :=
  (η.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_warmTransportCartesianCloseEffect_le Q s))

private theorem tendsto_normalExpectation_closeEffect (Q : Set Coordinate)
    (η : LocalExpectation (CartesianCutFock Q)) (hη : η ∈ localTraceClassSubspace) :
    Tendsto (fun j ↦ η (warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j))) atTop (𝓝 0) := by
  let S : Submodule ℂ (LocalExpectation (CartesianCutFock Q)) := {
    carrier := {θ | Tendsto (fun j ↦ θ (warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j)))
      atTop (𝓝 0)}
    zero_mem' := by simpa only [mem_ofPred_eq, zero_apply] using tendsto_const_nhds
    add_mem' := by
      intro a c ha hc
      change Tendsto _ atTop (𝓝 0) at ha hc ⊢
      simpa only [add_apply, add_zero] using ha.add hc
    smul_mem' := by
      intro c a ha
      change Tendsto _ atTop (𝓝 0) at ha ⊢
      simpa only [smul_apply, smul_zero] using ha.const_smul c }
  have hSpan : Submodule.span ℂ (range (vectorExpectation (H := CartesianCutFock Q))) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    exact tendsto_vectorExpectation_closeEffect Q f
  change η ∈ closure (↑(Submodule.span ℂ (range (vectorExpectation (H := CartesianCutFock Q)))) : Set _) at hη
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ω, hω, hDist⟩ := Metric.mem_closure_iff.mp hη (ε / 2) (half_pos hε)
  have hωT := Metric.tendsto_nhds.mp (show ω ∈ S from hSpan hω) (ε / 2) (half_pos hε)
  filter_upwards [hωT] with j hj
  let A := warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j)
  have h₁ : ‖η A - ω A‖ < ε / 2 := (norm_expectation_closeEffect_le Q _ (η - ω)).trans_lt
    (by simpa only [dist_eq_norm] using hDist)
  have h₂ : ‖ω A‖ < ε / 2 := by simpa only [A, dist_zero_right] using hj
  exact (dist_triangle (η A) (ω A) 0).trans_lt (by
    rw [dist_zero_right, dist_eq_norm]
    linarith only [h₁, h₂])

/-- Uniform disappearance of close-pair mass on a compact set of normal states. -/
theorem eventually_uniform_cartesianCloseEffect_of_compact (Q : Set Coordinate)
    {K : Set (LocalExpectation (CartesianCutFock Q))} (hK : IsCompact K)
    (hNormal : K ⊆ (↑(localTraceClassSubspace (H := CartesianCutFock Q)) : Set _)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ η ∈ K,
      ‖η (warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j))‖ < ε := by
  classical
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let U (η : K) := Metric.ball η.val δ
  have hCover : K ⊆ ⋃ η : K, U η := fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self hδ⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hCover
  have hSmall (η : K) : ∀ᶠ j : ℕ in atTop,
      ‖η.val (warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j))‖ < δ := by
    have h := Metric.tendsto_nhds.mp (tendsto_normalExpectation_closeEffect Q η.val (hNormal η.property)) δ hδ
    simpa only [dist_zero_right] using h
  filter_upwards [S.eventually_all.mpr (fun η _ ↦ hSmall η)] with j hj η hη
  obtain ⟨ω, hω, hBall⟩ := mem_iUnion₂.mp (hS hη)
  let A := warmTransportCartesianCloseEffect Q (warmTransportCloseThreshold j)
  have h₁ : ‖η A - ω.val A‖ < δ := (norm_expectation_closeEffect_le Q _ (η - ω.val)).trans_lt
    (by simpa only [U, Metric.mem_ball, dist_eq_norm] using hBall)
  have h₂ : ‖ω.val A‖ < δ := hj ω hω
  calc
    ‖η A‖ = ‖(η A - ω.val A) + ω.val A‖ := by rw [sub_add_cancel]
    _ ≤ ‖η A - ω.val A‖ + ‖ω.val A‖ := norm_add_le _ _
    _ < ε := by dsimp only [δ] at h₁ h₂; linarith

end
end BoseEinstein
