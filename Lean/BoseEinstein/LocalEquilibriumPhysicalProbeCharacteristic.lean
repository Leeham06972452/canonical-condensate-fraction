import BoseEinstein.LocalEquilibriumThermalFieldProbe
import BoseEinstein.LocalEquilibriumSmoothProbeDensity

/-! # The continuum probe coefficient in the actual local orbital chart -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private memLp_terminalField from BoseEinstein.LocalEquilibriumCoherentState

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A Cartesian orbital representative expressed on physical Euclidean
position space. -/
def terminalProbeSpatial (f : (Fin 3 → ℝ) → ℂ) (x : Position) : ℂ :=
  f (WithLp.ofLp x)

theorem contDiff_terminalProbeSpatial {f : (Fin 3 → ℝ) → ℂ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (terminalProbeSpatial f) :=
  hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.contDiff

theorem hasCompactSupport_terminalProbeSpatial {f : (Fin 3 → ℝ) → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (terminalProbeSpatial f) :=
  hf.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph

private theorem terminalProbe_zero_off_terminalCube (L : SideLength) {f : (Fin 3 → ℝ) → ℂ}
    (hf : Function.support f ⊆ terminalCubeInterior L) {x : Fin 3 → ℝ}
    (hx : x ∉ cartesianTerminalCube L.val) : f x = 0 := by
  apply notMem_support.mp
  intro h
  apply hx
  exact mem_univ_pi.mpr fun j ↦ ⟨(mem_univ_pi.mp (hf h) j).1, (mem_univ_pi.mp (hf h) j).2.le⟩

private theorem integral_terminalCube_mul_field (L : SideLength)
    {f : (Fin 3 → ℝ) → ℂ} (hLoc : Function.support f ⊆ terminalCubeInterior L)
    (φ : LocalContinuousField) :
    (∫ x, f x * conj (localContinuousFieldCartesian φ x)
      ∂cartesianCutVolume (cartesianTerminalCube L.val)) =
      continuousFieldProbePairing (terminalProbeSpatial f) φ := by
  let g (x : Fin 3 → ℝ) := f x * conj (localContinuousFieldCartesian φ x)
  change (∫ x in cartesianTerminalCube L.val, g x) = _
  rw [← integral_indicator (measurableSet_cartesianTerminalCube L.val)]
  have hZero : (cartesianTerminalCube L.val).indicator g = g := by
    funext x
    by_cases hx : x ∈ cartesianTerminalCube L.val
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp [g, terminalProbe_zero_off_terminalCube L hLoc hx]
  rw [hZero]
  let m := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hm : MeasurePreserving m := PiLp.volume_preserving_ofLp (Fin 3)
  exact (hm.integral_comp' g).symm

/-- The test's local orbital norm is its physical Euclidean squared norm. -/
theorem norm_terminalProbeSpatial_eq (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior L) :
    ‖u‖ ^ 2 = ∫ x, ‖terminalProbeSpatial f x‖ ^ 2 := by
  rw [← integral_lp_norm_sq, integral_congr_ae (hRep.mono fun x hx ↦ by rw [hx])]
  let g (x : Fin 3 → ℝ) := ‖f x‖ ^ 2
  change (∫ x in cartesianTerminalCube L.val, g x) = _
  rw [← integral_indicator (measurableSet_cartesianTerminalCube L.val)]
  have hZero : (cartesianTerminalCube L.val).indicator g = g := by
    funext x
    by_cases hx : x ∈ cartesianTerminalCube L.val
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp [g, terminalProbe_zero_off_terminalCube L hLoc hx]
  rw [hZero]
  let m := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hm : MeasurePreserving m := PiLp.volume_preserving_ofLp (Fin 3)
  exact (hm.integral_comp' g).symm

/-- The (L^2) field orbital has the same pairing as the physical
continuous-field test. -/
theorem inner_halfOpenFieldOrbital_eq_terminalProbeSpatial (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior L) (φ : LocalContinuousField) :
    ⟪halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L) φ, u⟫_ℂ =
      continuousFieldProbePairing (terminalProbeSpatial f) φ := by
  rw [L2.inner_def]
  have hF := (memLp_terminalField L measurable_localContinuousFieldCartesian
    (integrable_sq_localContinuousFieldCartesian L) φ).coeFn_toLp
  have hEq : (fun x ↦ ⟪halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
        (integrable_sq_localContinuousFieldCartesian L) φ x, u x⟫_ℂ)
      =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)]
        fun x ↦ f x * conj (localContinuousFieldCartesian φ x) := by
    filter_upwards [hF, hRep] with x hφ hx
    change halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L) φ x = _ at hφ
    rw [hφ, hx, RCLike.inner_apply]
  rw [integral_congr_ae hEq]
  exact integral_terminalCube_mul_field L hLoc φ

/-- The local Weyl characteristic is the classical continuous-field phase
times the vacuum factor in the physical orbital norm. -/
theorem halfOpenCoherentMixture_weyl_eq_spatialProbe (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior L)
    (ν : Measure LocalContinuousField) [IsFiniteMeasure ν] :
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    restrictCartesianSymmetricExpectation _ (halfOpenCoherentMixture L ν p)
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap =
        Complex.exp ((-(∫ x, ‖terminalProbeSpatial f x‖ ^ 2) / 2 : ℝ) : ℂ) *
          ∫ φ, localFieldWeylPhase (continuousFieldProbePairing (terminalProbeSpatial f) φ) ∂ν := by
  intro p
  have hMeas : AEStronglyMeasurable p ν :=
    (stronglyMeasurable_halfOpenFieldOrbital L _ _).aestronglyMeasurable
  have hNorm : (‖u‖ : ℂ) ^ 2 = ((∫ x, ‖terminalProbeSpatial f x‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofReal_pow ‖u‖ 2).symm.trans (congrArg Complex.ofReal (norm_terminalProbeSpatial_eq L u hRep hLoc))
  have hInner : ⟪u, u⟫_ℂ = ((∫ x, ‖terminalProbeSpatial f x‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K u).trans hNorm
  rw [halfOpenCoherentMixture_weyl L ν hMeas u, hInner]
  have hPair (φ : LocalContinuousField) : ⟪p φ, u⟫_ℂ =
      continuousFieldProbePairing (terminalProbeSpatial f) φ :=
    inner_halfOpenFieldOrbital_eq_terminalProbeSpatial L u hRep hLoc φ
  have hConj (φ : LocalContinuousField) : ⟪u, p φ⟫_ℂ = conj (⟪p φ, u⟫_ℂ) :=
    (inner_conj_symm u (p φ)).symm
  simp_rw [hConj, hPair, localFieldWeylPhase]
  congr 2
  push_cast
  ring

/-- The actual Weyl test on the symmetric half-open local cut has the
manuscript's continuum thermal and condensate characteristic. -/
theorem halfOpenCoherentMixture_weyl_eq_localEquilibriumWeylCoefficient {β : ℝ}
    (hβ : 0 < β) (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hf : ContDiff ℝ smoothOrder f) (hCompact : HasCompactSupport f)
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior L) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    let ν := (μ.prod (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ))).map
      addConstantContinuousField
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    restrictCartesianSymmetricExpectation _ (halfOpenCoherentMixture L ν p)
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap =
      localEquilibriumWeylCoefficient μ (continuumThermalWeylCovariance β) (terminalProbeSpatial f) := by
  intro ν p
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hCf := hasCompactSupport_terminalProbeSpatial hCompact
  have hSf := contDiff_terminalProbeSpatial hf
  have hInt : Integrable (terminalProbeSpatial f) (volume : Measure Position) :=
    hSf.continuous.integrable_of_hasCompactSupport hCf
  obtain ⟨R, hR⟩ := hCf.isCompact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hSupport (x : Position) (hx : (N : ℝ) < ‖x‖) : terminalProbeSpatial f x = 0 := by
    apply notMem_support.mp
    intro hx'
    exact (not_lt_of_ge (hR x (subset_tsupport _ hx'))) (hN.trans hx)
  exact (halfOpenCoherentMixture_weyl_eq_spatialProbe L u hRep hLoc ν).trans
    (localEquilibriumWeylCoefficient_eq_continuous_field hβ N hInt hSupport μ).symm

end
end BoseEinstein
