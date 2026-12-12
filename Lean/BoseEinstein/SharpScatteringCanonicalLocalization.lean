import BoseEinstein.CanonicalHusimiFockLift
import BoseEinstein.CanonicalBoundedTranslationCovariance
import BoseEinstein.CanonicalHardSphereTranslationCovariance
import BoseEinstein.LocalEquilibriumEntropyDefect
import BoseEinstein.SharpScatteringAnnularFockLower
import BoseEinstein.SharpScatteringCartesianObservable
import BoseEinstein.SharpScatteringObservableLocalization

/-!
# Exact localization of the annular scattering bound in canonical states
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal InnerProductSpace

noncomputable section

@[simp] theorem SectorSpectralTrial.asFockTrial_sharpScatteringObservableMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v)
    (A : ∀ n, ConfigurationL2 ⟨n, b.side⟩ →L[ℂ] ConfigurationL2 ⟨n, b.side⟩) :
    s.asFockTrial.sharpScatteringObservableMean A = s.sharpScatteringObservableMean (A b.particles) := by
  unfold FockSpectralTrial.sharpScatteringObservableMean
  rw [tsum_eq_single b.particles]
  · simp [FockSpectralTrial.weightedSectorObservable]
  · intro n hn
    simp [FockSpectralTrial.weightedSectorObservable, hn]

/-- Restrict the isolated partner to a torus window while keeping the
same normalized annulus used in the physical energy bound. -/
def annularScatteringWindowOperator (b : Box) {l : ℝ} (hl : 0 < l)
    (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) : ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  isolatedShellSectorOperator volume (torusScatteringShellKernel b.side (sharpScatteringAnnulusDensity l)) Q
    (torusScatteringExclusion b.side l)
    (measurable_torusScatteringShellKernel b.side (measurable_sharpScatteringAnnulusDensity l))
    hQ (measurableSet_torusScatteringExclusion b.side l) (sharpScatteringAnnulus_data hl).2.2.2.choose
    (torusScatteringShellKernel_bound b.side (measurable_sharpScatteringAnnulusDensity l)
      (sharpScatteringAnnulus_data hl).2.2.2.choose_spec)

@[simp] theorem annularScatteringWindowOperator_univ (b : Box) {l : ℝ} (hl : 0 < l) :
    annularScatteringWindowOperator b hl univ MeasurableSet.univ =
      annularScatteringFockOperator b.side hl b.particles := by
  rcases b with ⟨n, L⟩
  cases n with
  | zero => simp [annularScatteringWindowOperator, annularScatteringFockOperator, torusScatteringFockOperator,
      isolatedShellSectorOperator]
  | succ n => rfl

/-- The physical sector-shell expectation per unit volume is the exact
unit-cube expectation whenever the spectral wave covariance is stationary. -/
theorem SectorSpectralTrial.annularScattering_unitCube_eq_of_waveCovariance {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (hCov : s.translationInvariantWaveCovariance)
    (hL : 1 ≤ b.side.val) {l : ℝ} (hl : 0 < l) :
    s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl (torusShellUnitCube b.side)
      (measurableSet_torusShellUnitCube b.side)) =
      s.asFockTrial.sharpScatteringObservableMean (annularScatteringFockOperator b.side hl) / b.side.val ^ 3 := by
  rw [SectorSpectralTrial.asFockTrial_sharpScatteringObservableMean, ← annularScatteringWindowOperator_univ b hl]
  exact s.torusIsolatedShellExpectation_unitCube_eq_of_waveCovariance
    (measurable_sharpScatteringAnnulusDensity l) l (sharpScatteringAnnulus_data hl).2.2.2.choose_spec hCov hL

/-- Stationarity determines the localized annular expectation for every
measurable choice of partner window. -/
theorem SectorSpectralTrial.annularScatteringWindow_eq_of_waveCovariance {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (hCov : s.translationInvariantWaveCovariance) {l : ℝ} (hl : 0 < l)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl Q hQ) =
      ((volume : Measure (Torus b.side)).real Q / b.side.val ^ 3) *
        s.asFockTrial.sharpScatteringObservableMean (annularScatteringFockOperator b.side hl) := by
  rw [SectorSpectralTrial.asFockTrial_sharpScatteringObservableMean, ← annularScatteringWindowOperator_univ b hl]
  let hh := measurable_sharpScatteringAnnulusDensity l
  let B := (sharpScatteringAnnulus_data hl).2.2.2.choose
  let hB := (sharpScatteringAnnulus_data hl).2.2.2.choose_spec
  let ψ (i : s.Index) := (formEmbedding b v (s.state i)).val
  have hNorm (i : s.Index) : ‖ψ i‖ = 1 := s.orthonormal_state.norm_eq_one i
  have hS : Summable (fun i ↦ s.weight i * ‖ψ i‖ ^ 2) := by
    simpa only [hNorm, one_pow, mul_one] using s.weight_sum.summable
  exact torusIsolatedShellExpectation_eq_volume_mul b.side (measurable_torusScatteringShellKernel b.side hh)
    (measurableSet_torusScatteringExclusion b.side l) B (torusScatteringShellKernel_bound b.side hh hB)
    s.weight ψ hQ s.weight_nonneg hS
    (torusIsolatedShellPartnerMeasure_isAddLeftInvariant_of_waveCovariance hh l hB s.weight ψ s.weight_nonneg hS hCov)

/-- The unit center window of the common Cartesian cut has torus volume
one and is inside the fundamental position chart. -/
theorem volumeReal_annularScatteringPartnerCube (L : SideLength) {l : ℝ} (hl : 0 < l)
    (hL : 1 + 6 * l ≤ L.val) :
    (volume : Measure (Torus L)).real (localTorusPositionLift L ⁻¹' annularScatteringPartnerCube l) = 1 := by
  let P := annularScatteringPartnerCube l
  have hP : MeasurableSet P := measurableSet_localHalfOpenCube _ _
  have hSub : P ⊆ localHalfOpenCube 0 L.val := by
    intro x hx d hd
    have h := hx d hd
    change 3 * l ≤ x d ∧ x d < 3 * l + 1 at h
    change x d ∈ Ico ((0 : Fin 3 → ℝ) d) ((0 : Fin 3 → ℝ) d + L.val)
    simp only [Pi.zero_apply, zero_add, mem_Ico]
    exact ⟨by linarith only [h.1, hl.le], by linarith only [h.2, hl.le, hL]⟩
  have h := (measurePreserving_localTorusPositionLift L).restrict_preimage hP
  rw [Measure.restrict_restrict_of_subset hSub] at h
  have hMass := congrArg (fun m : Measure (Fin 3 → ℝ) ↦ m univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at hMass
  change (volume : Measure (Torus L)).real (localTorusPositionLift L ⁻¹' P) = 1
  rw [measureReal_def, hMass]
  change ((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube (fun _ ↦ 3 * l) 1) univ).toReal = 1
  rw [restrict_localHalfOpenCube_eq, Measure.restrict_apply_univ, volume_localClosedCube _ zero_le_one, one_pow,
    ENNReal.ofReal_one, ENNReal.toReal_one]

/-- The shifted unit partner window used for the Cartesian cut has the
same canonical scattering expectation as the original unit window. -/
theorem SectorSpectralTrial.annularScattering_shiftedUnitCube_eq {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (hCov : s.translationInvariantWaveCovariance) {l : ℝ} (hl : 0 < l)
    (hL : 1 + 6 * l ≤ b.side.val) :
    s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl
      (localTorusPositionLift b.side ⁻¹' annularScatteringPartnerCube l)
      ((measurePreserving_localTorusPositionLift b.side).measurable (measurableSet_localHalfOpenCube _ _))) =
      s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl (torusShellUnitCube b.side)
        (measurableSet_torusShellUnitCube b.side)) := by
  have hL₀ : 1 ≤ b.side.val := by linarith only [hl.le, hL]
  rw [s.annularScatteringWindow_eq_of_waveCovariance hCov hl, s.annularScattering_unitCube_eq_of_waveCovariance hCov hL₀ hl,
    volumeReal_annularScatteringPartnerCube b.side hl hL, one_div, div_eq_mul_inv, mul_comm]

theorem canonicalBounded_annularScattering_unitCube_eq (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hL : 1 ≤ b.side.val) {l : ℝ} (hl : 0 < l) :
    let s := canonicalBoundedSectorTrial b v T
    s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl (torusShellUnitCube b.side)
      (measurableSet_torusShellUnitCube b.side)) =
      s.asFockTrial.sharpScatteringObservableMean (annularScatteringFockOperator b.side hl) / b.side.val ^ 3 :=
  (canonicalBoundedSectorTrial b v T).annularScattering_unitCube_eq_of_waveCovariance
    (canonicalBoundedSectorTrial_waveCovariance b v T) hL hl

theorem canonicalHardSphere_annularScattering_unitCube_eq (b : Box) (a : SideLength) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) (hL : 1 ≤ b.side.val) {l : ℝ} (hl : 0 < l) :
    let s := canonicalHardSphereSectorTrial b a T hZ
    s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl (torusShellUnitCube b.side)
      (measurableSet_torusShellUnitCube b.side)) =
      s.asFockTrial.sharpScatteringObservableMean (annularScatteringFockOperator b.side hl) / b.side.val ^ 3 :=
  (canonicalHardSphereSectorTrial b a T hZ).annularScattering_unitCube_eq_of_waveCovariance
    (canonicalHardSphereSectorTrial_waveCovariance b a T hZ) hL hl

set_option maxHeartbeats 1000000 in
/-- For the actual canonical bounded gas, the normalized lower bound uses
the localized unit-cube form and the physical partition free energy. -/
theorem exists_sharpScattering_canonicalBounded_freeEnergy_lower (v : BoundedRepulsion)
    {aPhys β₀ D F ε : ℝ} (haPhys : 0 < aPhys) (haV : 0 < v.scatteringLength)
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (b : Box) {u β l : ℝ}
      (hu : 0 < u) (hβ : β₀ ≤ β) (hl : 0 < l),
      1 ≤ b.side.val → u ≤ u₀ → u ≤ l → l ≤ 1 → 3 * l ≤ b.side.val / 2 → u ^ (-(1 / 2 : ℝ)) ≤ b.side.val →
      (u / aPhys) * v.range < l / 2 → b.density ≤ D →
      let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
        inv_pos.mpr (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      let w := v.localTorusScaled (div_pos hu haPhys)
      let s := canonicalBoundedSectorTrial b w T
      let G := rescaledKineticCoefficient * canonicalFreeEnergy b (.bounded w) T / b.volume +
        idealContinuumLogPressure β / β
      G ≤ F * u →
      (1 - ε) ^ 2 * (v.scatteringLength / aPhys) *
        s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl (torusShellUnitCube b.side)
          (measurableSet_torusShellUnitCube b.side)) - C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤ G / u := by
  obtain ⟨C, hC, u₀, hu₀, hLower⟩ :=
    exists_sharpScattering_annularBoundedFock_freeEnergy_lower v haPhys haV hβ₀ hD hF hε
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro b u β l hu hβ hl hL hU hul hl₁ hSmall hSize hRange hDensity T w s G hG
  have hFree : s.asFockTrial.rescaledFreeEnergy (hβ₀.trans_le hβ) =
      rescaledKineticCoefficient * canonicalFreeEnergy b (.bounded w) T := by
    rw [SectorSpectralTrial.asFockTrial_rescaledFreeEnergy]
    exact congrArg (rescaledKineticCoefficient * ·) (canonicalBoundedSectorTrial_energy_sub_entropy b w T)
  have hResult := hLower b.side hu hβ hl hL hU hul hl₁ hSmall hSize hRange s.asFockTrial
    s.asFockTrial_weightedSectorEnergy_summable
    (by simpa only [SectorSpectralTrial.asFockTrial_meanParticles, Box.density, Box.volume] using hDensity)
    (by simpa only [hFree, G, Box.volume] using hG)
  rw [← canonicalBounded_annularScattering_unitCube_eq b w T hL hl] at hResult
  simpa only [hFree, G, Box.volume] using hResult

set_option maxHeartbeats 1000000 in
/-- For the actual canonical hard-sphere gas, a fixed interior comparison
repulsion gives the corresponding localized lower bound. -/
theorem exists_sharpScattering_canonicalHardSphere_freeEnergy_lower (v : BoundedRepulsion)
    {aPhys β₀ D F ε : ℝ} (haPhys : 0 < aPhys) (hv : v.range ≤ aPhys) (haV : 0 < v.scatteringLength)
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (b : Box) {u β l : ℝ}
      (hu : 0 < u) (hβ : β₀ ≤ β) (hl : 0 < l),
      1 ≤ b.side.val → u ≤ u₀ → u ≤ l → l ≤ 1 → 3 * l ≤ b.side.val / 2 → u ^ (-(1 / 2 : ℝ)) ≤ b.side.val →
      (u / aPhys) * v.range < l / 2 → b.density ≤ D →
      let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
        inv_pos.mpr (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      let a : SideLength := ⟨u, hu⟩
      ∀ hZ : 0 < interactionPartitionFunction b (.hardSphere a) T,
      let s := canonicalHardSphereSectorTrial b a T hZ
      let G := rescaledKineticCoefficient * canonicalFreeEnergy b (.hardSphere a) T / b.volume +
        idealContinuumLogPressure β / β
      G ≤ F * u →
      (1 - ε) ^ 2 * (v.scatteringLength / aPhys) *
        s.sharpScatteringObservableMean (annularScatteringWindowOperator b hl (torusShellUnitCube b.side)
          (measurableSet_torusShellUnitCube b.side)) - C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤ G / u := by
  obtain ⟨C, hC, u₀, hu₀, hLower⟩ :=
    exists_sharpScattering_annularHardSphereFock_freeEnergy_lower v haPhys hv haV hβ₀ hD hF hε
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro b u β l hu hβ hl hL hU hul hl₁ hSmall hSize hRange hDensity T a hZ s G hG
  have hFree : s.asFockTrial.rescaledFreeEnergy (hβ₀.trans_le hβ) =
      rescaledKineticCoefficient * canonicalFreeEnergy b (.hardSphere a) T := by
    rw [SectorSpectralTrial.asFockTrial_rescaledFreeEnergy]
    exact congrArg (rescaledKineticCoefficient * ·) (canonicalHardSphereSectorTrial_energy_sub_entropy b a T hZ)
  have hResult := hLower b.side hu hβ hl hL hU hul hl₁ hSmall hSize hRange s.asFockTrial
    s.asFockTrial_weightedSectorEnergy_summable
    (by simpa only [SectorSpectralTrial.asFockTrial_meanParticles, Box.density, Box.volume] using hDensity)
    (by simpa only [hFree, G, Box.volume] using hG)
  rw [← canonicalHardSphere_annularScattering_unitCube_eq b a T hZ hL hl] at hResult
  simpa only [hFree, G, Box.volume] using hResult

end
end BoseEinstein
