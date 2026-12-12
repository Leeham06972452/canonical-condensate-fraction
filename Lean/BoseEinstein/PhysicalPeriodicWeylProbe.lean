import BoseEinstein.CanonicalPeriodicWeylHighCutoff
import BoseEinstein.LocalStateWeylProbeEmbedding

/-!
# Local physical Weyl probes in the periodic Cartesian Hilbert space
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ComplexConjugate

noncomputable section

open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private terminalCartesianLift measurePreserving_terminalCartesianLift
  from BoseEinstein.CanonicalTerminalModalFock
open private terminalMeshCoordinate_project from BoseEinstein.CanonicalTerminalOccupationRounding
open private cartesianPlaneWave memLp_cartesianPlaneWave from BoseEinstein.CartesianFockExponential
open private scatteringTrialCenteredCube measurePreserving_scatteringTrialCenteredPosition
  measurableSet_scatteringTrialCenteredCube closedBall_subset_scatteringTrialCenteredCube
  from BoseEinstein.ScatteringTrialPeriodicProfile

private theorem measurePreserving_terminalCartesianProject (L : SideLength) :
    MeasurePreserving (localTorusPositionProject L)
      (cartesianCutVolume (cartesianTerminalCube L.val)) (volume : Measure (Torus L)) := by
  let U := measurePreserving_terminalCartesianLift L
  have hp : Measurable (localTorusPositionProject L) := (continuous_localTorusPositionProject L).measurable
  refine ⟨hp, ?_⟩
  change (volume.restrict (cartesianTerminalCube L.val)).map (localTorusPositionProject L) = volume
  rw [← U.map_eq, Measure.map_map hp U.measurable]
  rw [show localTorusPositionProject L ∘ terminalCartesianLift L = id from
    funext (fun x ↦ funext (fun j ↦ terminalMeshCoordinate_project L (x j))), Measure.map_id]

private def physicalCartesianProbeFun (L : SideLength) (f : Position → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  f (centeredPosition L (localTorusPositionProject L x))

private theorem memLp_physicalCartesianProbeFun (L : SideLength) {f : Position → ℂ} (hf : Measurable f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2)) :
    MemLp (physicalCartesianProbeFun L f) 2 (cartesianCutVolume (cartesianTerminalCube L.val)) := by
  have h : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hf₂
  exact ((h.restrict (scatteringTrialCenteredCube L)).comp_measurePreserving
    (measurePreserving_scatteringTrialCenteredPosition L)).comp_measurePreserving
    (measurePreserving_terminalCartesianProject L)

/-- A local physical probe, periodized in the same centered convention
used in its Fourier integral, in the actual Cartesian orbital chart. -/
def physicalCartesianWeylProbe (L : SideLength) {f : Position → ℂ} (hf : Measurable f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2)) : CartesianCutOrbital (cartesianTerminalCube L.val) :=
  (memLp_physicalCartesianProbeFun L hf hf₂).toLp _

/-- The local Fourier probe coefficients in the measured character are
the exact coordinates of the underlying periodized position probe. -/
theorem cartesianOrbitalMode_physicalCartesianWeylProbe (L : SideLength) (k : Mode)
    {f : Position → ℂ} (hf : Measurable f) (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    {R : ℝ} (hR : R < L.val / 2) (hSupp : ∀ x : Position, R < ‖x‖ → f x = 0) :
    cartesianOrbitalMode L (physicalCartesianWeylProbe L hf hf₂) k = weylProbeCoefficient L f k := by
  let Q := cartesianTerminalCube L.val
  let U := measurePreserving_terminalCartesianProject L
  let g (x : Torus L) := conj (planeWave L k x) * f (centeredPosition L x)
  have hWave : Continuous (planeWave L k) := continuous_const.mul
    (continuous_finsetProd _ (fun j _ ↦ (fourier (k j)).continuous.comp (continuous_apply j)))
  have hg : Measurable g := (Complex.continuous_conj.comp hWave).measurable.mul
    (hf.comp (measurePreserving_scatteringTrialCenteredPosition L).measurable)
  unfold cartesianOrbitalMode
  rw [L2.inner_def]
  have h : (fun x ↦ ⟪cartesianPlaneWave L k x, physicalCartesianWeylProbe L hf hf₂ x⟫_ℂ)
      =ᵐ[cartesianCutVolume Q] (fun x ↦ g (localTorusPositionProject L x)) := by
    filter_upwards [(memLp_cartesianPlaneWave L k).coeFn_toLp,
      (memLp_physicalCartesianProbeFun L hf hf₂).coeFn_toLp] with x hA hB
    change cartesianPlaneWave L k x = _ at hA
    change physicalCartesianWeylProbe L hf hf₂ x = _ at hB
    rw [hA, hB, RCLike.inner_apply]
    exact mul_comm _ _
  rw [integral_congr_ae h]
  calc
    _ = ∫ x : Torus L, g x := by
      rw [← U.map_eq, integral_map U.measurable.aemeasurable hg.aestronglyMeasurable]
    _ = _ := integral_planeWave_conj_embeddedProbe L k hf hR hSupp

/-- A locally supported probe has its original squared norm in the
physical periodic Hilbert space. -/
theorem norm_physicalCartesianWeylProbe_sq (L : SideLength)
    {f : Position → ℂ} (hf : Measurable f) (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    {R : ℝ} (hR : R < L.val / 2) (hSupp : ∀ x : Position, R < ‖x‖ → f x = 0) :
    ‖physicalCartesianWeylProbe L hf hf₂‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  let U := (measurePreserving_scatteringTrialCenteredPosition L).comp (measurePreserving_terminalCartesianProject L)
  let Q := scatteringTrialCenteredCube L
  let G (x : Position) := ‖f x‖ ^ 2
  have hG : Measurable G := hf.norm.pow_const _
  rw [← integral_lp_norm_sq]
  have h : (fun x ↦ ‖physicalCartesianWeylProbe L hf hf₂ x‖ ^ 2) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)]
      fun x ↦ G (centeredPosition L (localTorusPositionProject L x)) := by
    filter_upwards [(memLp_physicalCartesianProbeFun L hf hf₂).coeFn_toLp] with x hx
    change physicalCartesianWeylProbe L hf hf₂ x = _ at hx
    rw [hx]
    rfl
  rw [integral_congr_ae h]
  calc
    _ = ∫ x in Q, G x := by
      rw [← U.map_eq, integral_map U.measurable.aemeasurable hG.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [← integral_indicator (measurableSet_scatteringTrialCenteredCube L)]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x ↦ by
        by_cases hx : x ∈ Q
        · exact indicator_of_mem hx _
        · rw [indicator_of_notMem hx]
          change 0 = ‖f x‖ ^ 2
          rw [show f x = 0 from hSupp x
            (lt_of_not_ge fun hh ↦ hx (closedBall_subset_scatteringTrialCenteredCube L hR (by
              simpa only [Metric.mem_closedBall, dist_zero_right] using hh)))]
          norm_num)

private theorem norm_selectedModeProjection_tail_sq (L : SideLength) (S : Finset Mode)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    ‖u - selectedModeProjection L S u‖ ^ 2 =
      ‖u‖ ^ 2 - ∑ k : S, ‖cartesianOrbitalMode L u k‖ ^ 2 := by
  let α := selectedModeCoordinates L S u
  let p := selectedModeProjection L S u
  have hp : p = selectedModeOrbital L S α := rfl
  have ho : ⟪p, u - p⟫_ℂ = 0 := by
    rw [inner_sub_right, hp, inner_selectedModeOrbital, inner_selectedModeOrbital,
      selectedModeCoordinates_selectedModeOrbital]
    exact sub_self _
  have hN := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (x := p) (y := u - p) ho
  rw [add_comm p (u - p), sub_add_cancel, ← pow_two, ← pow_two, ← pow_two] at hN
  have hpSq : ‖p‖ ^ 2 = ∑ k : S, ‖cartesianOrbitalMode L u k‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hp, inner_selectedModeOrbital, selectedModeCoordinates_selectedModeOrbital,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hpSq] at hN
  exact eq_sub_of_add_eq (add_comm _ _ |>.trans hN.symm)

/-- The squared vacuum correction at a physical cutoff equals the exact
lost Fourier mass, with the original position-space norm. -/
theorem norm_physicalCartesianWeylProbe_tail_sq (L : SideLength) (S : Finset Mode)
    {f : Position → ℂ} (hf : Measurable f) (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    {R : ℝ} (hR : R < L.val / 2) (hSupp : ∀ x : Position, R < ‖x‖ → f x = 0) :
    let u := physicalCartesianWeylProbe L hf hf₂
    ‖u - selectedModeProjection L S u‖ ^ 2 =
      (∫ x, ‖f x‖ ^ 2) - ∑ k : S, ‖weylProbeCoefficient L f k‖ ^ 2 := by
  dsimp only
  rw [norm_selectedModeProjection_tail_sq, norm_physicalCartesianWeylProbe_sq L hf hf₂ hR hSupp]
  simp_rw [cartesianOrbitalMode_physicalCartesianWeylProbe L _ hf hf₂ hR hSupp]

/-- Physical high-frequency Weyl error for a local probe. The occupation
term uses the canonical energy per unit box volume and goes to zero
under a uniform energy-density cap and a diverging cutoff. -/
theorem SectorSpectralTrial.norm_periodicWeylExpectation_physicalProbe_cutoff_le
    {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    {f : Position → ℂ} (hf : Measurable f) (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    {R P : ℝ} (hR : R < b.side.val / 2) (hSupp : ∀ x : Position, R < ‖x‖ → f x = 0) (hP : 0 < P) :
    let u := physicalCartesianWeylProbe b.side hf hf₂
    let S := weylLowModes b.side P
    let D := (∫ x, ‖f x‖ ^ 2) - ∑ k : S, ‖weylProbeCoefficient b.side f k‖ ^ 2
    ‖s.periodicWeylExpectation u - s.periodicWeylExpectation (selectedModeProjection b.side S u)‖ ≤
      Real.exp ((∫ x, ‖f x‖ ^ 2) / 2) *
        (2 * Real.sqrt (D + (∫ x, ‖f x‖) ^ 2 * (s.energy / b.side.val ^ 3) / P ^ 2) + D / 2) := by
  let M := (Real.sqrt (b.side.val ^ 3))⁻¹ * ∫ x, ‖f x‖
  have hM₀ : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg (fun _ ↦ norm_nonneg _))
  have hM (k : Mode) : ‖cartesianOrbitalMode b.side (physicalCartesianWeylProbe b.side hf hf₂) k‖ ≤ M := by
    rw [cartesianOrbitalMode_physicalCartesianWeylProbe b.side k hf hf₂ hR hSupp]
    exact norm_weylProbeCoefficient_le b.side f k
  have h := s.norm_periodicWeylExpectation_lowModes_sub_le hs (physicalCartesianWeylProbe b.side hf hf₂)
    hP hM₀ (fun k _ ↦ hM k)
  dsimp only at h ⊢
  rw [norm_physicalCartesianWeylProbe_sq b.side hf hf₂ hR hSupp,
    norm_physicalCartesianWeylProbe_tail_sq b.side _ hf hf₂ hR hSupp] at h
  have hEnergy : (M / P) ^ 2 * s.energy = (∫ x, ‖f x‖) ^ 2 * (s.energy / b.side.val ^ 3) / P ^ 2 := by
    dsimp only [M]
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt (pow_nonneg b.side.property.le _)]
    ring
  rwa [hEnergy] at h

end
end BoseEinstein
