import BoseEinstein.StaticProbePhysicalTraceBound
import BoseEinstein.BoundedRealMultiplication

/-! The endpoint operator of the actual weighted bridge law. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal InnerProductSpace ComplexConjugate

open private measurable_staticInteractionWeight from BoseEinstein.SparseFieldTiltedStationarity
open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

private theorem staticInteractionWeight_le_one (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (ω : ConfigurationPath b.particles b.side) : staticInteractionWeight b v w t ω ≤ 1 := by
  unfold staticInteractionWeight
  refine (mul_le_mul' (interactionPathWeight_le_one b v ht.le ω) ?_).trans_eq (one_mul _)
  unfold wholePeriodFieldWeight staticFieldHalfWeight staticFieldHalfOccupation
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
    (integral_nonneg (fun u ↦ Finset.sum_nonneg (fun i _ ↦ hw₀ (ω u i))))

private theorem staticInteractionWeight_memLp (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) :
    MemLp (fun ω ↦ ((staticInteractionWeight b v w t ω).toReal : ℂ)) ∞
      (freePathLaw b.particles b.side t) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (measurable_staticInteractionWeight b v hw t).ennreal_toReal).aestronglyMeasurable 1
  exact Eventually.of_forall (fun ω ↦ by
    change ‖((staticInteractionWeight b v w t ω).toReal : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (staticInteractionWeight_le_one b v hw₀ ht ω))

/-- The labelled heat operator weighted by a repulsive static one-body field. -/
def staticProbePathOperator (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  ((endpointPull b.particles b.side t 0).toContinuousLinearMap.adjoint.comp
    (boundedRealMultiplication (fun ω ↦ (staticInteractionWeight b v w t ω).toReal)
      (staticInteractionWeight_memLp b v hw hw₀ ht))).comp
    (endpointPull b.particles b.side t 1).toContinuousLinearMap

theorem staticProbePathOperator_pathPairing (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (f g : ConfigurationL2 b) :
    ⟪f, staticProbePathOperator b v hw hw₀ ht g⟫_ℂ =
      ∫ ω, conj (f (ω 0)) * g (ω 1) ∂(freePathLaw b.particles b.side t).withDensity
        (staticInteractionWeight b v w t) := by
  let U := endpointPull b.particles b.side t 0
  let V := endpointPull b.particles b.side t 1
  let W := fun ω ↦ (staticInteractionWeight b v w t ω).toReal
  let M := boundedRealMultiplication W (staticInteractionWeight_memLp b v hw hw₀ ht)
  change ⟪f, U.toContinuousLinearMap.adjoint (M (V g))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_staticInteractionWeight b v hw t)
      (Eventually.of_forall (fun ω ↦ (staticInteractionWeight_le_one b v hw₀ ht ω).trans_lt ENNReal.one_lt_top))]
  apply integral_congr_ae
  filter_upwards [endpointPull_ae b.particles b.side t 0 f, endpointPull_ae b.particles b.side t 1 g,
    boundedRealMultiplication_ae W (staticInteractionWeight_memLp b v hw hw₀ ht) (V g)] with ω hf hg hM
  change (U.toContinuousLinearMap f) ω = _ at hf
  change (V g) ω = _ at hg
  change (M (V g)) ω = _ at hM
  rw [RCLike.inner_apply, hf, hM, hg, Complex.real_smul]
  unfold W
  ring

private def staticProbeKernel (b : Box) (v : Interaction) (t : ℝ)
    (w : Torus b.side → ℝ) (p : LabelledEndpoints b) : ℂ :=
  ((wholePeriodInteractingFieldKernel b v t w p).toReal : ℂ)

private theorem staticProbeKernel_measurable (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) : Measurable (staticProbeKernel b v t w) :=
  Complex.continuous_ofReal.measurable.comp (measurable_wholePeriodInteractingFieldKernel b v hw t).ennreal_toReal

private theorem staticProbeKernel_norm_bound (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖staticProbeKernel b v t w p‖ ≤ C := by
  obtain ⟨C, hC, hB⟩ := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v ht hw₀
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun p ↦ ?_⟩
  rw [staticProbeKernel, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hC (hB p)

theorem staticProbePathOperator_kernelPairing (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (f g : ConfigurationL2 b) :
    ⟪f, staticProbePathOperator b v hw hw₀ ht g⟫_ℂ =
      ∫ p, conj (f p.1) * staticProbeKernel b v t w p * g p.2 ∂EndpointVolume b := by
  let U (p : LabelledEndpoints b) := conj (f p.1) * g p.2
  let W := staticInteractionWeight b v w t
  have hW := measurable_staticInteractionWeight b v hw t
  have hU : Measurable U := (continuous_star.measurable.comp
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  obtain ⟨C, hC, hB⟩ := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v ht hw₀
  calc
    _ = ∫ ω, U (pathEndpoints b ω) ∂(freePathLaw b.particles b.side t).withDensity W :=
      staticProbePathOperator_pathPairing b v hw hw₀ ht f g
    _ = ∫ p, U p ∂((freePathLaw b.particles b.side t).withDensity W).map (pathEndpoints b) :=
      (integral_map (measurable_pathEndpoints b).aemeasurable hU.aestronglyMeasurable).symm
    _ = ∫ p, ((wholePeriodInteractingFieldKernel b v t w p).toReal) • U p ∂EndpointVolume b := by
      rw [weightedEndpointLaw_eq_withDensity b ht hW,
        integral_withDensity_eq_integral_toReal_smul (measurable_bridgeEndpointKernel b t hW)
          (Eventually.of_forall (fun p ↦ (hB p).trans_lt (lt_top_iff_ne_top.mpr hC)))]
      rfl
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p ↦ by
        dsimp only [U, staticProbeKernel]
        rw [Complex.real_smul]
        ring)

private theorem staticProbePairing_integrable (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (f g : ConfigurationL2 b) :
    Integrable (fun p ↦ conj (f p.1) * staticProbeKernel b v t w p * g p.2) (EndpointVolume b) := by
  have hf : Integrable f (volume : Measure (Configuration b)) := (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable g (volume : Measure (Configuration b)) := (Lp.memLp g).integrable (by norm_num)
  obtain ⟨C, _, hB⟩ := staticProbeKernel_norm_bound b v hw₀ ht
  apply ((hf.norm.mul_prod hg.norm).const_mul C).mono'
  · apply Measurable.aestronglyMeasurable
    exact ((continuous_star.measurable.comp ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).mul
      (staticProbeKernel_measurable b v t hw)).mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  · exact Eventually.of_forall (fun p ↦ by
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc
        _ ≤ ‖f p.1‖ * C * ‖g p.2‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB p) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring)

private theorem staticProbeRowAverage_eq_inner (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) (g : ConfigurationL2 b) :
    (∫ Y, staticProbeKernel b v t w (X, Y) * g Y) = ⟪staticProbeKernelRow b v hw hw₀ ht X, g⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [staticProbeKernelRow_ae b v hw hw₀ ht X] with Y hY
  rw [RCLike.inner_apply, hY, Complex.conj_ofReal, mul_comm]
  rfl

theorem staticProbePathOperator_ae_row (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (g : ConfigurationL2 b) :
    staticProbePathOperator b v hw hw₀ ht g =ᵐ[volume] fun X ↦ ⟪staticProbeKernelRow b v hw hw₀ ht X, g⟫_ℂ := by
  let A (X : Configuration b) := ∫ Y, staticProbeKernel b v t w (X, Y) * g Y
  have hA : Measurable A := ((staticProbeKernel_measurable b v t hw).mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C, _, hB⟩ := staticProbeKernel_norm_bound b v hw₀ ht
  have hg : Integrable g (volume : Measure (Configuration b)) := (Lp.memLp g).integrable (by norm_num)
  have hLp : MemLp A 2 volume := by
    refine MemLp.of_bound hA.aestronglyMeasurable (C * ∫ Y, ‖g Y‖) (Eventually.of_forall (fun X ↦ ?_))
    have hMeas : Measurable (fun Y ↦ staticProbeKernel b v t w (X, Y) * g Y) :=
      ((staticProbeKernel_measurable b v t hw).comp (measurable_const.prodMk measurable_id)).mul
        (Lp.stronglyMeasurable g).measurable
    have hLe (Y : Configuration b) : ‖staticProbeKernel b v t w (X, Y) * g Y‖ ≤ C * ‖g Y‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB (X, Y)) (norm_nonneg _)
    have hInt := (hg.norm.const_mul C).mono' hMeas.aestronglyMeasurable (Eventually.of_forall hLe)
    change ‖∫ Y, staticProbeKernel b v t w (X, Y) * g Y‖ ≤ _
    calc
      _ ≤ ∫ Y, ‖staticProbeKernel b v t w (X, Y) * g Y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ Y, C * ‖g Y‖ := integral_mono hInt.norm (hg.norm.const_mul C) hLe
      _ = _ := integral_const_mul _ _
  have hOp : staticProbePathOperator b v hw hw₀ ht g = hLp.toLp A := by
    apply ext_inner_left ℂ
    intro f
    rw [staticProbePathOperator_kernelPairing b v hw hw₀ ht f g,
      integral_prod _ (staticProbePairing_integrable b v hw hw₀ ht f g), L2.inner_def]
    simp_rw [mul_assoc, integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with X hX
    rw [RCLike.inner_apply, hX, mul_comm]
  rw [hOp]
  exact hLp.coeFn_toLp.trans (Eventually.of_forall (fun X ↦ staticProbeRowAverage_eq_inner b v hw hw₀ ht X g))

theorem isSelfAdjoint_staticProbePathOperator (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) :
    IsSelfAdjoint (staticProbePathOperator b v hw hw₀ ht) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪staticProbePathOperator b v hw hw₀ ht f, g⟫_ℂ = ⟪f, staticProbePathOperator b v hw hw₀ ht g⟫_ℂ
  rw [← inner_conj_symm, staticProbePathOperator_kernelPairing b v hw hw₀ ht,
    ← integral_conj, staticProbePathOperator_kernelPairing b v hw hw₀ ht]
  have hSwap := Measure.measurePreserving_swap (μ := (volume : Measure (Configuration b)))
    (ν := (volume : Measure (Configuration b)))
  have h := hSwap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : LabelledEndpoints b ↦ conj (conj (g p.1) * staticProbeKernel b v t w p * f p.2))
  rw [← h]
  apply integral_congr_ae
  exact Eventually.of_forall (fun p ↦ by
    change conj (conj (g p.2) * staticProbeKernel b v t w p.swap * f p.1) = _
    unfold staticProbeKernel
    rw [← wholePeriodInteractingFieldKernel_symm b v t hw p, map_mul, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    ring)

private theorem staticProbeKernel_integral_comp (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (X Z : Configuration b) :
    (∫ Y, staticProbeKernel b v l w (X, Y) * staticProbeKernel b v r w (Y, Z)) =
      ((∫⁻ Y, wholePeriodInteractingFieldKernel b v l w (X, Y) *
        wholePeriodInteractingFieldKernel b v r w (Y, Z)).toReal : ℂ) := by
  obtain ⟨C, hC, hL⟩ := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v hl hw₀
  obtain ⟨D, hD, hR⟩ := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v hr hw₀
  let G (Y : Configuration b) := wholePeriodInteractingFieldKernel b v l w (X, Y) *
    wholePeriodInteractingFieldKernel b v r w (Y, Z)
  have hG : Measurable G := ((measurable_wholePeriodInteractingFieldKernel b v hw l).comp
    (measurable_const.prodMk measurable_id)).mul ((measurable_wholePeriodInteractingFieldKernel b v hw r).comp
      (measurable_id.prodMk measurable_const))
  have hFin (Y : Configuration b) : G Y < ∞ := lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top hC (hL (X, Y))) (ne_top_of_le_ne_top hD (hR (Y, Z))))
  have hI := integral_toReal (μ := (volume : Measure (Configuration b))) hG.aemeasurable (Eventually.of_forall hFin)
  simp only [staticProbeKernel, ← Complex.ofReal_mul, ← ENNReal.toReal_mul]
  change (∫ Y, ((G Y).toReal : ℂ)) = _
  rw [integral_complex_ofReal, hI]

/-- The weighted physical bridge composition gives a semigroup on labelled
configuration space. -/
theorem staticProbePathOperator_add (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    staticProbePathOperator b v hw hw₀ (add_pos hl hr) =
      (staticProbePathOperator b v hw hw₀ hl).comp (staticProbePathOperator b v hw hw₀ hr) := by
  ext g : 1
  apply Lp.ext
  have hCut := Measure.ae_ae_of_ae_prod (wholePeriodInteractingFieldKernel_add_ae b v hl hr hw hwC)
  filter_upwards [staticProbePathOperator_ae_row b v hw hw₀ (add_pos hl hr) g,
    staticProbePathOperator_ae_row b v hw hw₀ hl (staticProbePathOperator b v hw hw₀ hr g), hCut] with X hFull hComp hX
  simp only [ContinuousLinearMap.comp_apply] at hComp ⊢
  rw [hFull, hComp, ← staticProbeRowAverage_eq_inner]
  let row := staticProbeKernelRow b v hw hw₀ hl X
  let W (p : LabelledEndpoints b) := conj (row p.1) * staticProbeKernel b v r w p * g p.2
  have hWI : Integrable W (EndpointVolume b) := staticProbePairing_integrable b v hw hw₀ hr row g
  rw [staticProbePathOperator_kernelPairing b v hw hw₀ hr row g, integral_prod_symm W hWI]
  apply integral_congr_ae
  filter_upwards [hX] with Z hZ
  change staticProbeKernel b v (l + r) w (X, Z) * g Z = ∫ Y, W (Y, Z)
  have hInner : (∫ Y, W (Y, Z)) =
      ∫ Y, staticProbeKernel b v l w (X, Y) * staticProbeKernel b v r w (Y, Z) * g Z := by
    apply integral_congr_ae
    filter_upwards [staticProbeKernelRow_ae b v hw hw₀ hl X] with Y hY
    change row Y = _ at hY
    simp only [W, hY, Complex.conj_ofReal, staticProbeKernel]
  rw [hInner, integral_mul_const, staticProbeKernel_integral_comp b v hw hw₀ hl hr]
  simp only [staticProbeKernel, hZ]

/-- The positive-time path diagonal is the real quadratic form of the
weighted endpoint operator, by self-adjointness and bridge composition. -/
theorem staticProbePathDiagonal_eq_inner (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (ψ : BosonicL2 b) {t : ℝ} (ht : 0 < t) :
    staticProbePathDiagonal b v hw hw₀ ψ t = (⟪ψ.val, staticProbePathOperator b v hw hw₀ ht ψ.val⟫_ℂ).re := by
  let S := staticProbePathOperator b v hw hw₀ (half_pos ht)
  have hOp : staticProbePathOperator b v hw hw₀ ht = S.comp S := by
    have hTime : t / 2 + t / 2 = t := by ring
    have h := staticProbePathOperator_add b v hw hw₀ hwC (half_pos ht) (half_pos ht)
    change (fun (u : {u : ℝ // 0 < u}) ↦ staticProbePathOperator b v hw hw₀ u.property)
      ⟨t / 2 + t / 2, add_pos (half_pos ht) (half_pos ht)⟩ = S.comp S at h
    rwa [show (⟨t / 2 + t / 2, add_pos (half_pos ht) (half_pos ht)⟩ : {u : ℝ // 0 < u}) =
      ⟨t, ht⟩ from Subtype.ext hTime] at h
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_staticProbePathOperator b v hw hw₀ (half_pos ht))
  have hEq : ⟪S ψ.val, S ψ.val⟫_ℂ = ⟪ψ.val, S (S ψ.val)⟫_ℂ := hSym ψ.val (S ψ.val)
  rw [hOp, ContinuousLinearMap.comp_apply, ← hEq]
  change _ = RCLike.re ⟪S ψ.val, S ψ.val⟫_ℂ
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [staticProbePathDiagonal, dite_eq_left ht, OAI.IndicatorStrong.norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [staticProbePathOperator_ae_row b v hw hw₀ (half_pos ht) ψ.val] with X hX
  change S ψ.val X = _ at hX
  rw [hX]

/-- Cauchy–Schwarz for the physical weighted endpoint semigroup supplies
the dyadic diagonal bound for any normalized bosonic trial state. -/
theorem staticProbePathDiagonal_dyadic (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (ψ : BosonicL2 b) (hψ : ‖ψ‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    staticProbePathDiagonal b v hw hw₀ ψ (t / 2) ^ 2 ≤ staticProbePathDiagonal b v hw hw₀ ψ t := by
  let S := staticProbePathOperator b v hw hw₀ (half_pos ht)
  rw [staticProbePathDiagonal_eq_inner b v hw hw₀ hwC ψ (half_pos ht)]
  have h : |(⟪ψ.val, S ψ.val⟫_ℂ).re| ≤ ‖S ψ.val‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have hNorm : ‖ψ.val‖ = 1 := hψ
    simpa only [hNorm, one_mul] using norm_inner_le_norm (𝕜 := ℂ) ψ.val (S ψ.val)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
  rw [OAI.IndicatorStrong.norm_sq_integral]
  simp only [staticProbePathDiagonal, dite_eq_left ht]
  apply integral_congr_ae
  filter_upwards [staticProbePathOperator_ae_row b v hw hw₀ (half_pos ht) ψ.val] with X hX
  change S ψ.val X = _ at hX
  rw [hX]

/-- The exact bosonic trace of the positive-time repulsive endpoint heat
semigroup is the physical tilted loop partition. -/
theorem tsum_staticProbePathOperator_norm_sq_eq_loopMass
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) :
    let ht := half_pos (inv_pos.mpr T.property)
    (∑' n : Occupation b.particles, ENNReal.ofReal
      (‖staticProbePathOperator b v hw hw₀ ht ((occupationBasis b) n).val‖ ^ 2)) =
      canonicalStaticFieldLoopMeasure b v T w (-1) univ := by
  intro ht
  let t := T.val⁻¹ / 2
  let K := wholePeriodInteractingFieldKernel b v t w
  let H := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v ht hw₀
  have hRows (n : Occupation b.particles) :
      staticProbePathOperator b v hw hw₀ ht ((occupationBasis b) n).val =ᵐ[volume]
        fun X ↦ ⟪boundedEndpointKernelRow b (measurable_wholePeriodInteractingFieldKernel b v hw t)
          H.choose_spec.1 H.choose_spec.2 X, ((occupationBasis b) n).val⟫_ℂ :=
    staticProbePathOperator_ae_row b v hw hw₀ ht ((occupationBasis b) n).val
  rw [occupationTrace_eq_boundedEndpointKernel b (measurable_wholePeriodInteractingFieldKernel b v hw t)
    H.choose_spec.1 H.choose_spec.2 _ hRows]
  have hLoop := lintegral_canonicalStaticFieldLoopMeasure_cut b v T hw (-1)
    (show Measurable (1 : LabelledEndpoints b → ℝ≥0∞) from measurable_const)
  have hTime : (-1 : ℝ) / T.val / 2 = -t := by rw [neg_div, neg_div, one_div]
  rw [hTime] at hLoop
  simpa only [K, Pi.one_apply, lintegral_const, mul_one, one_mul, Measure.restrict_univ,
    wholePeriodInteractingFieldKernel] using hLoop.symm

end
end BoseEinstein
