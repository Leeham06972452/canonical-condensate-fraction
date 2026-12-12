import BoseEinstein.StaticProbePhysicalPressure
import BoseEinstein.CanonicalDilationTerminalReadout
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact canonical probe normalizations and the cold cut log derivative. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private map_endpointVolume_canonicalDilationEndpoints from BoseEinstein.CanonicalDilationPartition
open private canonicalLoopBranch from BoseEinstein.CanonicalVacancyHalves
open private coldStaticField_measurable coldStaticField_nonneg from BoseEinstein.StaticProbePhysicalPressure

noncomputable section

private theorem abs_cutFieldSum_le (b : Box) {f : Torus b.side → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (X : Configuration b) :
    |cutFieldSum b f X| ≤ (b.particles : ℝ) * C := by
  rw [← Real.norm_eq_abs, cutFieldSum]
  calc
    _ ≤ ∑ i : Fin b.particles, ‖f (X i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin b.particles, C := Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs]
      exact hC (X i)
    _ = _ := by simp

/-- The negative logarithm of the exact time-cut Laplace transform has
derivative equal to the expectation in the normalized time-cut tilt. -/
theorem hasDerivAt_neg_log_canonicalCutPartitionRatio (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (z : ℝ) :
    let μ := canonicalCutLaw b v T
    let S := cutFieldSum b f
    HasDerivAt (fun t ↦ -Real.log (staticFieldPartitionRatio μ S (-t)))
      (∫ X, S X ∂staticFieldTiltedLaw μ S (-z)) z := by
  intro μ S
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) :=
    isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hS : Measurable S := measurable_cutFieldSum b hf
  have hBound : ∀ X, |S X| ≤ (b.particles : ℝ) * C := abs_cutFieldSum_le b hC
  rw [integral_staticFieldTiltedLaw μ hS hBound]
  have h := hasDerivAt_log_staticFieldPartitionRatio μ hS hBound (-z)
  have h' := (h.comp z (hasDerivAt_id z).neg).neg
  change HasDerivAt (fun t ↦ -Real.log (staticFieldPartitionRatio μ S (-t))) _ z at h'
  simpa only [mul_neg, mul_one, neg_neg] using h'

/-- The derivative in the manuscript is the spectral occupation of the
physical hard-sphere cutoff state at the very same tilt parameter. -/
theorem hasDerivAt_neg_log_coldCutGibbsTrial (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {η : Torus b.side → ℝ} (hm : Measurable η)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    {z : ℝ} (hz : 0 ≤ z) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz hZ
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    HasDerivAt (fun t ↦ -Real.log (staticFieldPartitionRatio
      (canonicalCutLaw b (.hardSphere a) T) S (-t)))
      (∑' j, s.weight j * ∫ X, S X * ‖(formEmbedding b (.hardSphere a) (s.state j)).val X‖ ^ 2) z := by
  intro s S
  let μ := canonicalCutLaw b (.hardSphere a) T
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.hardSphere a) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hBound₀ (x : Torus b.side) : |η x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hrange x).1 (hrange x).2
  have h := hasDerivAt_neg_log_canonicalCutPartitionRatio b (.hardSphere a) T hZ
    (hm.pow_const 2) hBound₀ z
  change HasDerivAt _ (∫ X, S X ∂staticFieldTiltedLaw μ S (-z)) z at h
  rw [integral_staticFieldTiltedLaw μ (measurable_cutFieldSum b (hm.pow_const 2))
    (abs_cutFieldSum_le b hBound₀),
    ← (coldCutGibbsTrial_occupation_hasSum b a T hm hη hrange hK₀ hK hz hZ).tsum_eq] at h
  exact h

/-- The physical Gibbs variational barrier and cutoff energy estimate give
the uniform lower bound on the cold cut log derivative for `0 ≤ z ≤ 1`. -/
theorem coldCut_logDerivative_ge_of_pressureBarrier (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) {η : Torus b.side → ℝ} (hm : Measurable η)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {field barrier meanBound : ℝ} (hfield : 0 ≤ field) (hCost : 0 < field + K)
    (hTemp : T.val * meanBound ≤ barrier / 2) :
    let μ := canonicalCutLaw b (.hardSphere a) T
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    (∫ X, S X ∂μ) ≤ meanBound →
    barrier ≤ -canonicalStaticFieldPressure b (.hardSphere a) T (fun x ↦ η x ^ 2) (-field) →
    ∀ z ∈ Icc (0 : ℝ) 1, barrier / (2 * (field + K)) ≤
      deriv (fun t ↦ -Real.log (staticFieldPartitionRatio μ S (-t))) z := by
  intro μ S hMean hBarrier z hz
  let v := Interaction.hardSphere a
  let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz.1 hZ
  let M := staticFieldTiltedMean μ S (-z)
  let w (x : Torus b.side) := field * η x ^ 2
  let E (i : s.Index) := quadraticEnergy b v (hilbertJetEquiv b (s.state i).val) +
    field * ∫ X, S X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) :=
    isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hfBound (x : Torus b.side) : |η x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hrange x).1 (hrange x).2
  have hmS : Measurable S := measurable_cutFieldSum b (hm.pow_const 2)
  have hSbound : ∀ X, |S X| ≤ (b.particles : ℝ) * 1 := abs_cutFieldSum_le b hfBound
  have hM₀ : 0 ≤ M := by
    rw [show M = (∫ X, S X ∂staticFieldTiltedLaw μ S (-z)) from
      (integral_staticFieldTiltedLaw μ hmS hSbound (-z)).symm]
    exact integral_nonneg fun X ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hOcc := coldCutGibbsTrial_occupation_hasSum b a T hm hη hrange hK₀ hK hz.1 hZ
  have hDerivative := hasDerivAt_neg_log_coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz.1 hZ
  rw [hDerivative.deriv, hOcc.tsum_eq]
  have hp : IsOpenQuotientMap (fun y : Fin 3 → ℝ ↦ fun j ↦ (y j : AddCircle b.side.val)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  have hCont : Continuous η := hp.continuous_comp_iff.mp hη.continuous
  have hw : Continuous w := (hCont.pow 2).const_mul field
  have hw₀ : ∀ x, 0 ≤ w x := coldStaticField_nonneg (η := η) hfield
  have hwBound (x : Torus b.side) : |w x| ≤ field := by
    rw [abs_of_nonneg (hw₀ x)]
    exact mul_le_of_le_one_right hfield (pow_le_one₀ (hrange x).1 (hrange x).2)
  have hField (X : Configuration b) : cutFieldSum b w X = field * S X := by
    change (∑ i : Fin b.particles, field * η (X i) ^ 2) = field * ∑ i : Fin b.particles, η (X i) ^ 2
    exact (Finset.mul_sum _ _ _).symm
  have hEn : HasSum (fun i ↦ s.weight i * E i) (s.energy + field * M) := by
    refine (s.energy_summable.hasSum.add (hOcc.mul_left field)).congr_fun (fun i ↦ ?_)
    change _ = _ + field * (s.weight i * ∫ X, S X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2)
    unfold E
    ring
  have hUpper := canonicalStaticFieldPressure_le_sectorTrial_of_diagonals b v T hZ
    hw.measurable hw₀ hwBound s E (s.energy + field * M) hEn (by
      intro i
      have h := hasDerivWithinAt_staticProbePathDiagonal_hardSphere b a hw hw₀ hwBound (s.state i)
      simp_rw [hField, mul_assoc, integral_const_mul] at h
      exact h)
  change -canonicalStaticFieldPressure b v T (fun x ↦ field * η x ^ 2) (-1) ≤ _ at hUpper
  rw [canonicalStaticFieldPressure_repulsive_mul] at hUpper
  have hExcess := coldCutGibbsTrial_excessFreeEnergy_le b a T hm hη hrange hK₀ hK hz.1 hZ
  have hJensen := (staticFieldPartitionRatio_log_bounds μ hmS hSbound (-z)).1
  have hMean₀ : 0 ≤ ∫ X, S X ∂μ :=
    integral_nonneg fun X ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLoss : -T.val * Real.log (staticFieldPartitionRatio μ S (-z)) ≤ T.val * meanBound := by
    have h := mul_le_of_le_one_left hMean₀ hz.2
    have hlog : -Real.log (staticFieldPartitionRatio μ S (-z)) ≤ meanBound := by
      linarith only [hJensen, h, hMean]
    convert mul_le_mul_of_nonneg_left hlog T.property.le using 1
    ring
  have hGrad := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hK₀
    (pow_le_one₀ hz.1 hz.2 : z ^ 2 ≤ 1)) hM₀
  change barrier / (2 * (field + K)) ≤ M
  apply (div_le_iff₀ (mul_pos (by norm_num) hCost)).mpr
  nlinarith only [hBarrier, hUpper, hExcess, hLoss, hTemp, hGrad]

/-- Integrating the cut log derivative on the whole tilt interval gives the
normalized cold Laplace bound. -/
theorem canonicalCutPartitionRatio_neg_one_le_of_logDerivative_ge (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (rate : ℝ) :
    let μ := canonicalCutLaw b v T
    let S := cutFieldSum b f
    (∀ z ∈ Icc (0 : ℝ) 1, rate ≤ deriv (fun t ↦ -Real.log (staticFieldPartitionRatio μ S (-t))) z) →
    staticFieldPartitionRatio μ S (-1) ≤ Real.exp (-rate) := by
  intro μ S hRate
  let P (z : ℝ) := -Real.log (staticFieldPartitionRatio μ S (-z))
  let G (z : ℝ) := P z - rate * z
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) :=
    isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hP (z : ℝ) := hasDerivAt_neg_log_canonicalCutPartitionRatio b v T hZ hf hC z
  have hG (z : ℝ) : HasDerivAt G (deriv P z - rate) z := by
    have hP' : HasDerivAt P (∫ X, S X ∂staticFieldTiltedLaw μ S (-z)) z := hP z
    rw [hP'.deriv]
    change HasDerivAt (P - (fun y : ℝ ↦ rate * y)) _ z
    simpa only [id_eq, mul_one] using (hP'.sub ((hasDerivAt_id z).const_mul rate))
  have hMono : MonotoneOn G (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ ↦ (hG z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hG z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by rw [(hG z).deriv]; exact sub_nonneg.mpr (hRate z (interior_subset hz)))
  have hBounds := hMono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [G, P, neg_zero, staticFieldPartitionRatio_zero, Real.log_one, mul_zero, sub_zero, mul_one] at hBounds
  have hPos := staticFieldPartitionRatio_pos μ (measurable_cutFieldSum b hf) (abs_cutFieldSum_le b hC) (-1)
  rw [← Real.exp_log hPos]
  exact Real.exp_le_exp.mpr (by linarith only [hBounds])

private theorem canonicalDilation_halfPeriod (s : SideLength) (T : Temperature) :
    let A := canonicalKineticDilationAmplitude s
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    τ.val⁻¹ / 2 = s.val ^ 2 * (T.val⁻¹ / 2) := by
  dsimp [canonicalKineticDilationAmplitude]
  rw [mul_inv, inv_inv]
  ring

private theorem loopBranchPath_canonicalDilation (b : Box) (s : SideLength) (t : ℝ)
    (e : LabelledEndpoints b) (r : LoopBranch b) :
    loopBranchPath (canonicalDilationBox b s) (s.val ^ 2 * t) (canonicalDilationEndpoints b s e) r =
      canonicalDilationPath b s (loopBranchPath b t e r) := by
  unfold loopBranchPath
  rw [windingDisplacement_canonicalDilation]
  exact bridgeTrajectory_canonicalDilation b s t e.1 (windingDisplacement b e r.1) r.2

private theorem canonicalDilationEndpoints_relabel (b : Box) (s : SideLength)
    (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :
    ((canonicalDilationEndpoints b s e).1,
      relabelConfiguration (canonicalDilationBox b s) σ (canonicalDilationEndpoints b s e).2) =
        canonicalDilationEndpoints b s (e.1, relabelConfiguration b σ e.2) := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [relabelConfiguration_apply, canonicalDilationEndpoints, canonicalDilationConfiguration]

private theorem loopBranchWeight_canonicalDilation (b : Box) (v : Interaction) (s : SideLength)
    {t : ℝ} (ht : 0 < t) (e : LabelledEndpoints b) (r : LoopBranch b) :
    loopBranchWeight (canonicalDilationBox b s) (v.canonicalDilation s (canonicalKineticDilationAmplitude s))
      (s.val ^ 2 * t) (canonicalDilationEndpoints b s e) r =
        ENNReal.ofReal s.val⁻¹ ^ Fintype.card (Direction b) * loopBranchWeight b v t e r := by
  have hTime : t / (canonicalKineticDilationAmplitude s).val = s.val ^ 2 * t := by
    unfold canonicalKineticDilationAmplitude
    rw [div_inv_eq_mul, mul_comm]
  unfold loopBranchWeight
  rw [windingDisplacement_canonicalDilation, displacementPDF_canonicalDilation b s ht,
    loopBranchPath_canonicalDilation, ← hTime, interactionPathWeight_canonicalDilation, mul_assoc]

private theorem lintegral_fixedPermutationLoopMeasure_canonicalDilation (b : Box) (v : Interaction)
    (s : SideLength) {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles))
    (F : LoopPathSample (canonicalDilationBox b s) → ℝ≥0∞) (hF : Measurable F) :
    let B := canonicalDilationBox b s
    let w := v.canonicalDilation s (canonicalKineticDilationAmplitude s)
    let f := Prod.map (canonicalDilationEndpoints b s) (id : LoopBranch b × LoopBranch b → _)
    (∫⁻ p, F p ∂fixedPermutationLoopMeasure B w (s.val ^ 2 * t) σ) =
      ∫⁻ p, F (f p) ∂fixedPermutationLoopMeasure b v t σ := by
  intro B w f
  let R := (loopBranchReference b).prod (loopBranchReference b)
  let κ := (ENNReal.ofReal s.val⁻¹ ^ Fintype.card (Direction b)) ^ 2
  let G := loopSampleWeight B w (s.val ^ 2 * t) σ
  let H := loopSampleWeight b v t σ
  have hf₀ : Measurable (canonicalDilationEndpoints b s) :=
    (continuous_canonicalDilationConfiguration b s).measurable.prodMap
      (continuous_canonicalDilationConfiguration b s).measurable
  have hf : Measurable f := hf₀.prodMap measurable_id
  have hMap : ((EndpointVolume b).prod R).map f = κ • (EndpointVolume B).prod R := by
    unfold f
    rw [← Measure.map_prod_map _ _ hf₀ measurable_id, Measure.map_id,
      map_endpointVolume_canonicalDilationEndpoints, Measure.prod_smul_left]
  have hPoint (p : LoopPathSample b) : G (f p) = κ * H p := by
    change loopBranchWeight B w (s.val ^ 2 * t) (canonicalDilationEndpoints b s p.1) p.2.1 *
        loopBranchWeight B w (s.val ^ 2 * t)
          ((canonicalDilationEndpoints b s p.1).1,
            relabelConfiguration B σ (canonicalDilationEndpoints b s p.1).2) p.2.2 = _
    rw [canonicalDilationEndpoints_relabel, loopBranchWeight_canonicalDilation b v s ht,
      loopBranchWeight_canonicalDilation b v s ht]
    dsimp only [κ, H, loopSampleWeight]
    rw [pow_two]
    ac_rfl
  have hG : Measurable G := measurable_loopSampleWeight B w _ σ
  have hH : Measurable H := measurable_loopSampleWeight b v t σ
  have hκ₀ : κ ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr s.property)).ne')
  have hκTop : κ ≠ ∞ := ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have h := lintegral_map (μ := (EndpointVolume b).prod R) (hG.mul hF) hf
  rw [hMap, lintegral_smul_measure, smul_eq_mul] at h
  change κ * (∫⁻ p, G p * F p ∂(EndpointVolume B).prod R) =
    (∫⁻ p, G (f p) * F (f p) ∂(EndpointVolume b).prod R) at h
  simp_rw [hPoint, mul_assoc] at h
  rw [lintegral_const_mul' κ (fun p : LoopPathSample b ↦ H p * F (f p)) hκTop] at h
  have hF' : Measurable (fun p : LoopPathSample b ↦ F (f p)) := hF.comp hf
  change (∫⁻ p, F p ∂((EndpointVolume B).prod R).withDensity G) =
    ∫⁻ p, F (f p) ∂((EndpointVolume b).prod R).withDensity H
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hF,
    lintegral_withDensity_eq_lintegral_mul _ hH hF']
  change (∫⁻ p, G p * F p ∂(EndpointVolume B).prod R) =
    ∫⁻ p, H p * F (f p) ∂(EndpointVolume b).prod R
  exact (ENNReal.mul_left_inj hκ₀ hκTop).mp (by simpa only [mul_comm κ] using h)

/-- Spatial dilation keeps the permutation, winding labels, and normalized
bridge noises of the exact canonical loop. -/
def canonicalDilationLoopSample (b : Box) (s : SideLength) (p : CanonicalLoopSample b) :
    CanonicalLoopSample (canonicalDilationBox b s) :=
  (p.1, canonicalDilationEndpoints b s p.2.1, p.2.2)

theorem measurable_canonicalDilationLoopSample (b : Box) (s : SideLength) :
    Measurable (canonicalDilationLoopSample b s) := by
  have h : Measurable (canonicalDilationEndpoints b s) :=
    (continuous_canonicalDilationConfiguration b s).measurable.prodMap
      (continuous_canonicalDilationConfiguration b s).measurable
  exact measurable_fst.prodMk ((h.comp measurable_snd.fst).prodMk measurable_snd.snd)

/-- Exact normalized canonical loop law under spatial and kinetic dilation. -/
theorem lintegral_canonicalLoopMeasure_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) (F : CanonicalLoopSample (canonicalDilationBox b s) → ℝ≥0∞)
    (hF : Measurable F) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    (∫⁻ p, F p ∂canonicalLoopMeasure B w τ) =
      ∫⁻ p, F (canonicalDilationLoopSample b s p) ∂canonicalLoopMeasure b v T := by
  intro B A w τ
  let f := canonicalDilationLoopSample b s
  rw [canonicalLoopMeasure, canonicalLoopMeasure, lintegral_smul_measure, lintegral_smul_measure,
    show interactionPartitionFunction B w τ = interactionPartitionFunction b v T from
      interactionPartitionFunction_canonicalDilation b v T s]
  unfold permutationLoopMeasure
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_finsetSum_measure]
  congr 2
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hι₁ : Measurable (fun p : LoopPathSample B ↦ (σ, p)) := measurable_const.prodMk measurable_id
  have hι₂ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  have hF' : Measurable (fun p : CanonicalLoopSample b ↦ F (canonicalDilationLoopSample b s p)) :=
    hF.comp (measurable_canonicalDilationLoopSample b s)
  rw [lintegral_map hF hι₁, lintegral_map hF' hι₂,
    show τ.val⁻¹ / 2 = s.val ^ 2 * (T.val⁻¹ / 2) from canonicalDilation_halfPeriod s T]
  exact lintegral_fixedPermutationLoopMeasure_canonicalDilation b v s (half_pos (inv_pos.mpr T.property)) σ
    (fun p ↦ F (σ, p)) (hF.comp hι₁)

/-- The path-law dilation holds as an equality of measures. -/
theorem map_canonicalLoopMeasure_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    (canonicalLoopMeasure b v T).map (canonicalDilationLoopSample b s) = canonicalLoopMeasure B w τ := by
  intro B A w τ
  ext U hU
  have hF : Measurable (U.indicator (1 : CanonicalLoopSample B → ℝ≥0∞)) := measurable_one.indicator hU
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU,
    lintegral_map hF (measurable_canonicalDilationLoopSample b s)]
  exact (lintegral_canonicalLoopMeasure_canonicalDilation b v T s _ hF).symm

/-- The common-cut position law dilates with the closed loop. -/
theorem map_canonicalCutLaw_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    (canonicalCutLaw b v T).map (canonicalDilationConfiguration b s) = canonicalCutLaw B w τ := by
  intro B A w τ
  rw [canonicalCutLaw, canonicalCutLaw,
    Measure.map_map (continuous_canonicalDilationConfiguration b s).measurable
      (measurable_canonicalCutConfiguration b),
    ← show (canonicalLoopMeasure b v T).map (canonicalDilationLoopSample b s) = canonicalLoopMeasure B w τ from
      map_canonicalLoopMeasure_canonicalDilation b v T s,
    Measure.map_map (measurable_canonicalCutConfiguration B) (measurable_canonicalDilationLoopSample b s)]
  rfl

private theorem canonicalLoopHalfPath_canonicalDilation (b : Box) (s : SideLength) (T : Temperature)
    (i : Bool) (p : CanonicalLoopSample b) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    canonicalLoopHalfPath B τ i (canonicalDilationLoopSample b s p) =
      canonicalDilationPath b s (canonicalLoopHalfPath b T i p) := by
  intro B A τ
  have hTime : τ.val⁻¹ / 2 = s.val ^ 2 * (T.val⁻¹ / 2) := canonicalDilation_halfPeriod s T
  unfold canonicalLoopHalfPath
  rw [hTime]
  cases i
  · exact loopBranchPath_canonicalDilation b s (T.val⁻¹ / 2) p.2.1 p.2.2.1
  · change loopBranchPath B (s.val ^ 2 * (T.val⁻¹ / 2))
        ((canonicalDilationEndpoints b s p.2.1).1,
          relabelConfiguration B p.1 (canonicalDilationEndpoints b s p.2.1).2) p.2.2.2 =
      canonicalDilationPath b s
        (loopBranchPath b (T.val⁻¹ / 2) (p.2.1.1, relabelConfiguration b p.1 p.2.1.2) p.2.2.2)
    rw [canonicalDilationEndpoints_relabel, loopBranchPath_canonicalDilation]

private theorem canonicalStaticFieldOccupation_canonicalDilation (b : Box) (s : SideLength)
    (T : Temperature) (f : Torus (canonicalDilationBox b s).side → ℝ) (p : CanonicalLoopSample b) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    canonicalStaticFieldOccupation B τ f (canonicalDilationLoopSample b s p) =
      canonicalStaticFieldOccupation b T (f ∘ canonicalDilationTorus b.side s) p := by
  intro B A τ
  have h (i : Bool) : canonicalLoopHalfPath B τ i (canonicalDilationLoopSample b s p) =
      canonicalDilationPath b s (canonicalLoopHalfPath b T i p) :=
    canonicalLoopHalfPath_canonicalDilation b s T i p
  unfold canonicalStaticFieldOccupation
  rw [h false, h true]
  rfl

/-- Pulling back the field and scaling its coupling by the kinetic-energy
factor preserves the actual canonical static partition ratio. -/
theorem canonicalStaticFieldPartitionRatio_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) {f : Torus (canonicalDilationBox b s).side → ℝ}
    (hf : Measurable f) (z : ℝ) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    staticFieldPartitionRatio (canonicalLoopMeasure B w τ)
      (canonicalStaticFieldOccupation B τ f) (A.val * z / τ.val) =
    staticFieldPartitionRatio (canonicalLoopMeasure b v T)
      (canonicalStaticFieldOccupation b T (f ∘ canonicalDilationTorus b.side s)) (z / T.val) := by
  intro B A w τ
  let g (p : CanonicalLoopSample B) := Real.exp ((A.val * z / τ.val) * canonicalStaticFieldOccupation B τ f p)
  have hg : Measurable g := ((measurable_canonicalStaticFieldOccupation B τ hf).const_mul _).exp
  have hμ : (canonicalLoopMeasure b v T).map (canonicalDilationLoopSample b s) =
      canonicalLoopMeasure B w τ := map_canonicalLoopMeasure_canonicalDilation b v T s
  have hz : A.val * z / τ.val = z / T.val := by
    change A.val * z / (A.val * T.val) = _
    exact mul_div_mul_left _ _ A.property.ne'
  change (∫ p, g p ∂canonicalLoopMeasure B w τ) = _
  rw [← hμ, integral_map (measurable_canonicalDilationLoopSample b s).aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  have hOcc : canonicalStaticFieldOccupation B τ f (canonicalDilationLoopSample b s p) =
      canonicalStaticFieldOccupation b T (f ∘ canonicalDilationTorus b.side s) p :=
    canonicalStaticFieldOccupation_canonicalDilation b s T f p
  change Real.exp ((A.val * z / τ.val) * canonicalStaticFieldOccupation B τ f
    (canonicalDilationLoopSample b s p)) = _
  rw [hz, hOcc]

/-- The exact physical static pressure scales as an energy. A negative
coupling gives the corresponding repulsive pressure barrier. -/
theorem canonicalStaticFieldPressure_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) {f : Torus (canonicalDilationBox b s).side → ℝ}
    (hf : Measurable f) (z : ℝ) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    canonicalStaticFieldPressure B w τ f (A.val * z) =
      A.val * canonicalStaticFieldPressure b v T (f ∘ canonicalDilationTorus b.side s) z := by
  intro B A w τ
  unfold canonicalStaticFieldPressure
  rw [canonicalStaticFieldPartitionRatio_canonicalDilation b v T s hf z]
  exact mul_assoc _ _ _

/-- The cut Laplace transform is dimensionless under the exact spatial
dilation, with its probe pulled back along the torus dilation. -/
theorem canonicalCutPartitionRatio_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) {f : Torus (canonicalDilationBox b s).side → ℝ}
    (hf : Measurable f) (z : ℝ) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    staticFieldPartitionRatio (canonicalCutLaw B w τ) (cutFieldSum B f) z =
      staticFieldPartitionRatio (canonicalCutLaw b v T)
        (cutFieldSum b (f ∘ canonicalDilationTorus b.side s)) z := by
  intro B A w τ
  have hμ : (canonicalCutLaw b v T).map (canonicalDilationConfiguration b s) =
      canonicalCutLaw B w τ := map_canonicalCutLaw_canonicalDilation b v T s
  unfold staticFieldPartitionRatio
  rw [← hμ, integral_map (continuous_canonicalDilationConfiguration b s).measurable.aemeasurable
    (((measurable_cutFieldSum B hf).const_mul z).exp.aestronglyMeasurable)]
  rfl

/-- The manuscript's repulsive coupling `ε/r²` transforms with the same
radius as the probe, and the static pressure transforms with the energy. -/
theorem canonicalStaticFieldPressure_repulsive_canonicalDilation_radius (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) {f : Torus (canonicalDilationBox b s).side → ℝ}
    (hf : Measurable f) (ε r : ℝ) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    canonicalStaticFieldPressure B (v.canonicalDilation s A) τ f (-(ε / (s.val * r) ^ 2)) =
      A.val * canonicalStaticFieldPressure b v T (f ∘ canonicalDilationTorus b.side s) (-(ε / r ^ 2)) := by
  intro B A τ
  have hField : -(ε / (s.val * r) ^ 2) = A.val * (-(ε / r ^ 2)) := by
    change -(ε / (s.val * r) ^ 2) = (s.val ^ 2)⁻¹ * (-(ε / r ^ 2))
    simp only [mul_pow, div_eq_mul_inv, mul_inv, mul_neg]
    ring
  rw [hField]
  exact canonicalStaticFieldPressure_canonicalDilation b v T s hf _

/-- In the density-one coordinates the manuscript's pressure is β⁻¹ times
the same canonical log ratio as in the physical box. -/
theorem canonicalStaticFieldPressure_manuscriptUnits (b : Box) (v : Interaction)
    (T : Temperature) {ρ : ℝ} (hρ : 0 < ρ)
    {f : Torus (canonicalDilationBox b (densityDilationScale hρ)).side → ℝ}
    (hf : Measurable f) (z : ℝ) :
    let s := densityDilationScale hρ
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    rescaledKineticCoefficient * canonicalStaticFieldPressure B (v.densityDilation hρ)
      (densityDilationTemperature hρ T) f (A.val * z) =
    (scaledInverseTemperature ρ T)⁻¹ * Real.log (staticFieldPartitionRatio (canonicalLoopMeasure b v T)
      (canonicalStaticFieldOccupation b T (f ∘ canonicalDilationTorus b.side s)) (z / T.val)) := by
  intro s B A
  let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
  have hτ : densityDilationTemperature hρ T = τ := Subtype.ext (densityDilationTemperature_val hρ T)
  have hCoeff : rescaledKineticCoefficient * (A.val * T.val) = (scaledInverseTemperature ρ T)⁻¹ := by
    rw [← densityDilationTemperature_val hρ T]
    simp only [densityDilationTemperature, mul_inv]
    rw [mul_left_comm, mul_inv_cancel₀ rescaledKineticCoefficient_pos.ne', mul_one]
  rw [hτ]
  change rescaledKineticCoefficient * canonicalStaticFieldPressure B (v.canonicalDilation s A) τ f (A.val * z) = _
  rw [canonicalStaticFieldPressure_canonicalDilation b v T s hf z]
  unfold canonicalStaticFieldPressure
  rw [show ∀ x : ℝ, rescaledKineticCoefficient * (A.val * (T.val * x)) =
    (rescaledKineticCoefficient * (A.val * T.val)) * x from fun x ↦ by ring, hCoeff]

end
end BoseEinstein
