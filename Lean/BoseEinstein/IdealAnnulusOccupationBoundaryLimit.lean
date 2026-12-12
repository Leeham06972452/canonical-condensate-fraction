import BoseEinstein.IdealAnnulusSeparatedOccupation

/-!
# Dirichlet norm and kinetic limits of the boundary collar

On each fixed particle cell the collar gives the ideal squared norms
and energy in the limit as its width tends to zero.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def collaredLabelledWave (L : SideLength) {N : ℕ} (k : ModeAssignment N) (ε : ℝ)
    (X : Fin N → Fin 3 → ℝ) : ℝ :=
  ∏ p : Fin N × Fin 3, dirichletSineTrial L (k p.1 p.2) ε (X p.1 p.2)

private theorem contDiff_collaredLabelledWave (L : SideLength) {N : ℕ} (k : ModeAssignment N) (ε : ℝ) :
    ContDiff ℝ smoothOrder (collaredLabelledWave L k ε) := by
  unfold collaredLabelledWave
  exact contDiff_prod fun p _ ↦ (contDiff_dirichletSineTrial L (k p.1 p.2) ε).comp
    ((contDiff_apply ℝ ℝ p.2).comp (contDiff_apply ℝ (Fin 3 → ℝ) p.1))

private theorem collaredDirichletOccupation_eq_sum (L : SideLength) {N : ℕ} (n : Occupation N) (ε : ℝ) :
    collaredDirichletOccupation L n ε =
      (occupationNormalization n).re • (fun X ↦ ∑ k : AssignmentFiber n, collaredLabelledWave L k.val ε X) := by
  have h (k : ModeAssignment N) (X : Fin N → Fin 3 → ℝ) :
      collaredLabelledWave L k ε X = dirichletConfigurationCollar L ε X * labelledDirichletWave L k X := by
    simp only [collaredLabelledWave, dirichletSineTrial, Finset.prod_mul_distrib, dirichletConfigurationCollar,
      labelledDirichletWave, dirichletCellWave, Fintype.prod_prod_type]
  funext X
  simp only [collaredDirichletOccupation, dirichletOccupationWave, Pi.smul_apply, smul_eq_mul,
    h, ← Finset.mul_sum]
  ring

private theorem norm_dirichletSineTrial_le (L : SideLength) (k : ℤ) (ε x : ℝ) :
    ‖dirichletSineTrial L k ε x‖ ≤ Real.sqrt (2 / L.val) := by
  rw [dirichletSineTrial, norm_mul, Real.norm_of_nonneg (dirichletIntervalCollar_nonneg L ε x)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (dirichletIntervalCollar_le_one L ε x)).trans
  rw [dirichletSineWave, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private theorem exists_norm_fderiv_collaredLabelledWave_le (L : SideLength) {N : ℕ}
    (k : ModeAssignment N) (e : Fin N → Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ X, ‖fderiv ℝ (collaredLabelledWave L k ε) X e‖ ≤ C := by
  classical
  let P := Fin N × Fin 3
  choose C hC hCb using fun p : P ↦ exists_norm_deriv_dirichletSineTrial_le L (k p.1 p.2)
  let A := Real.sqrt (2 / L.val)
  let M := ∑ p : P, (∏ _ ∈ Finset.univ.erase p, A) * (‖e p.1 p.2‖ * C p)
  refine ⟨M, Finset.sum_nonneg (fun p _ ↦ mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (hC p))), fun ε hε X ↦ ?_⟩
  let q (p : P) : (Fin N → Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) p.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin 3 → ℝ) p.1)
  let g (p : P) (Y : Fin N → Fin 3 → ℝ) := dirichletSineTrial L (k p.1 p.2) ε (Y p.1 p.2)
  let g' (p : P) := (fderiv ℝ (dirichletSineTrial L (k p.1 p.2) ε) (X p.1 p.2)).comp (q p)
  have hg (p : P) : HasFDerivAt (g p) (g' p) X :=
    (((contDiff_dirichletSineTrial L (k p.1 p.2) ε).differentiable (by simp)).differentiableAt.hasFDerivAt).comp
      X (q p).hasFDerivAt
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun p _ ↦ hg p)
  change ‖fderiv ℝ (fun Y ↦ ∏ p, g p Y) X e‖ ≤ _
  rw [h.fderiv, sum_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p _
  rw [smul_apply, smul_eq_mul, norm_mul]
  apply mul_le_mul
  · exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun z _ ↦ norm_dirichletSineTrial_le L (k z.1 z.2) ε (X z.1 z.2)))
  · change ‖fderiv ℝ (dirichletSineTrial L (k p.1 p.2) ε) (X p.1 p.2) (e p.1 p.2)‖ ≤ _
    rw [fderiv_eq_smul_deriv, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hCb p ε hε (X p.1 p.2)) (norm_nonneg _)
  · exact norm_nonneg _
  · exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private theorem exists_norm_fderiv_collaredDirichletOccupation_le (L : SideLength) {N : ℕ}
    (n : Occupation N) (e : Fin N → Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ X, ‖fderiv ℝ (collaredDirichletOccupation L n ε) X e‖ ≤ C := by
  let a := (occupationNormalization n).re
  choose C hC hCb using fun k : AssignmentFiber n ↦ exists_norm_fderiv_collaredLabelledWave_le L k.val e
  refine ⟨‖a‖ * ∑ k, C k, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ hC k), fun ε hε X ↦ ?_⟩
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (x := X) fun k : AssignmentFiber n ↦ fun _ ↦
    ((contDiff_collaredLabelledWave L k.val ε).differentiable (by simp)).differentiableAt.hasFDerivAt
  rw [collaredDirichletOccupation_eq_sum, (h.const_smul a).fderiv, smul_apply, sum_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hCb k ε hε X))
    (norm_nonneg _)

theorem measurableSet_dirichletConfigurationCell (L : SideLength) (N : ℕ) :
    MeasurableSet (dirichletConfigurationCell L N) :=
  MeasurableSet.pi (to_countable _) fun _ _ ↦ MeasurableSet.pi (to_countable _) fun _ _ ↦ measurableSet_Ioo

theorem dirichletConfigurationCell_subset_closedBall (L : SideLength) (N : ℕ) :
    dirichletConfigurationCell L N ⊆ Metric.closedBall (0 : Fin N → Fin 3 → ℝ) L.val := by
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg L.property.le]
  intro i
  rw [pi_norm_le_iff_of_nonneg L.property.le]
  intro j
  have hx := (mem_univ_pi.1 (mem_univ_pi.1 hX i)) j
  rw [Real.norm_of_nonneg hx.1.le]
  exact hx.2.le

private theorem isFiniteMeasure_volume_restrict_dirichletConfigurationCell (L : SideLength) (N : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin N → Fin 3 → ℝ)).restrict (dirichletConfigurationCell L N)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact
    (measure_mono (dirichletConfigurationCell_subset_closedBall L N)).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩

private theorem tendsto_integral_sq_of_eventuallyEq {ι X : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : ι → X → ℝ} {g : X → ℝ} {C : ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hB : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C)
    (hEq : ∀ᵐ x ∂μ, ∀ᶠ i in l, f i x = g x) :
    Tendsto (fun i ↦ ∫ x, f i x ^ 2 ∂μ) l (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C ^ 2)
    (Eventually.of_forall (fun i ↦ (hf i).pow 2)) ?_ (integrable_const _) ?_
  · filter_upwards [hB] with i hi
    filter_upwards [hi] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  · filter_upwards [hEq] with x hEq
    exact tendsto_const_nhds.congr' (hEq.mono fun _ hi ↦ congrArg (fun t : ℝ ↦ t ^ 2) hi.symm)

/-- The norm of the boundary-cutoff occupation converges to the norm of the
original Dirichlet occupation in the cell. -/
theorem tendsto_integral_collaredDirichletOccupation_sq (L : SideLength) {N : ℕ} (n : Occupation N) :
    Tendsto (fun ε : ℝ ↦ ∫ X in dirichletConfigurationCell L N, collaredDirichletOccupation L n ε X ^ 2)
      (𝓝[>] 0) (𝓝 (∫ X in dirichletConfigurationCell L N, dirichletOccupationWave L n X ^ 2)) := by
  have := isFiniteMeasure_volume_restrict_dirichletConfigurationCell L N
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin N → Fin 3 → ℝ) L.val).exists_bound_of_continuousOn
    (contDiff_dirichletOccupationWave L n).continuous.continuousOn
  refine tendsto_integral_sq_of_eventuallyEq (C := C)
    (fun ε ↦ (contDiff_collaredDirichletOccupation L n ε).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem (measurableSet_dirichletConfigurationCell L N)] with X hX
    rw [collaredDirichletOccupation, norm_mul, Real.norm_of_nonneg (dirichletConfigurationCollar_nonneg L ε X)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (dirichletConfigurationCollar_le_one L ε X)).trans
      (hC X (dirichletConfigurationCell_subset_closedBall L N hX))
  · filter_upwards [ae_restrict_mem (measurableSet_dirichletConfigurationCell L N)] with X hX
    exact (eventuallyEq_collaredDirichletOccupation_at_interior L n hX).mono fun _ h ↦ h.eq_of_nhds

/-- The boundary collar loses no limiting squared directional derivative
norm on the cell. -/
theorem tendsto_integral_fderiv_collaredDirichletOccupation_sq (L : SideLength) {N : ℕ}
    (n : Occupation N) (e : Fin N → Fin 3 → ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ X in dirichletConfigurationCell L N,
      fderiv ℝ (collaredDirichletOccupation L n ε) X e ^ 2) (𝓝[>] 0)
      (𝓝 (∫ X in dirichletConfigurationCell L N, fderiv ℝ (dirichletOccupationWave L n) X e ^ 2)) := by
  have := isFiniteMeasure_volume_restrict_dirichletConfigurationCell L N
  obtain ⟨C, _, hC⟩ := exists_norm_fderiv_collaredDirichletOccupation_le L n e
  refine tendsto_integral_sq_of_eventuallyEq (C := C)
    (fun ε ↦ (((contDiff_collaredDirichletOccupation L n ε).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact Eventually.of_forall (hC ε hε)
  · filter_upwards [ae_restrict_mem (measurableSet_dirichletConfigurationCell L N)] with X hX
    exact (eventuallyEq_collaredDirichletOccupation_at_interior L n hX).mono fun _ h ↦
      congrArg (fun f : (Fin N → Fin 3 → ℝ) →L[ℝ] ℝ ↦ f e) h.fderiv_eq

end
end BoseEinstein
