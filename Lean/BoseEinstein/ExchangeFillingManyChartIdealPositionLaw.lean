import BoseEinstein.ExchangeFillingNativeManyChartGradientLaw
import BoseEinstein.ExchangeFillingManyChartIdealGibbsInput
import BoseEinstein.ScatteringTrialFiniteBornWeights

/-! The position law of the original massive ideal auxiliary occupation mixture. -/

namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators
noncomputable section

open private oneModeWeyl_zero_apply from BoseEinstein.ScatteringTrialFiniteBornWeights
open private weylOccupationLabelMeasure measurable_weylLabels from BoseEinstein.ScatteringTrialPositionTruncation

local notation "Ideal" => ℕ × ExcitedOccupation
local instance : MeasurableSpace Ideal := ⊤
local instance : DiscreteMeasurableSpace Ideal := ⟨fun _ ↦ trivial⟩

private theorem displacedThermalEigenbasis_noDisplacement (M : SideLength) (i : Ideal) :
    displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement M 0)) i = lp.single 2 i 1 := by
  have h0 : constantOrbitalDisplacement M 0 = 0 := by simp [constantOrbitalDisplacement]
  rw [h0, displacedThermalEigenbasis_apply]
  apply lp.ext
  funext j
  rw [← occupationWaveSlice_apply _ j.2 j.1, occupationWaveSlice_unitaryLift, oneModeWeyl_zero_apply]
  rfl

/-- The definite normalized position law of one undisplaced ideal occupation. -/
def manyChartIdealOccupationPositionLaw (M : SideLength) (i : Ideal) :
    Measure (CoherentPositionConfiguration (Torus M)) :=
  let b : Box := ⟨idealExchangeInputNumber i, M⟩
  let a := (grandOccupationZeroModeEquiv.symm i).2
  Measure.map (Sigma.mk b.particles) ((volume : Measure (Configuration b)).withDensity
    (fun x ↦ ENNReal.ofReal (‖((occupationBasis b) a).val x‖ ^ 2)))

set_option backward.isDefEq.respectTransparency false in
private theorem displacedOccupationBornLaw_single (M : SideLength) (i : Ideal) :
    displacedOccupationBornLaw M (lp.single 2 i 1) = manyChartIdealOccupationPositionLaw M i := by
  let n := idealExchangeInputNumber i
  let a := (grandOccupationZeroModeEquiv.symm i).2
  have ha : (grandOccupationZeroModeEquiv ⟨n, a⟩) = i := grandOccupationZeroModeEquiv.apply_symm_apply i
  have hAux : displacedOccupationSectorProjection M n (lp.single 2 i 1) = (occupationBasis ⟨n, M⟩) a := by
    rw [displacedOccupationSectorProjection_apply]
    apply (occupationBasis ⟨n, M⟩).repr.injective
    rw [(occupationBasis ⟨n, M⟩).repr_self]
    apply lp.ext
    funext b
    rw [repr_displacedOccupationSectorWave, lp.single_apply, lp.single_apply]
    have hEquiv : (grandOccupationZeroModeEquiv ⟨n, b⟩ = i) ↔ b = a := by
      rw [← ha]
      exact grandOccupationZeroModeEquiv.injective.eq_iff.trans (by simp)
    simp only [Pi.single_apply, hEquiv]
  have hOther (m : ℕ) (hm : m ≠ n) : displacedOccupationSectorProjection M m (lp.single 2 i 1) = 0 := by
    rw [displacedOccupationSectorProjection_apply]
    apply (occupationBasis ⟨m, M⟩).repr.injective
    rw [map_zero]
    apply lp.ext
    funext b
    rw [repr_displacedOccupationSectorWave, lp.single_apply]
    have hNe : grandOccupationZeroModeEquiv ⟨m, b⟩ ≠ i := fun h ↦
      hm (congrArg Sigma.fst (grandOccupationZeroModeEquiv.injective (h.trans ha.symm)))
    simp [Ne.symm hNe]
  ext S hS
  rw [displacedOccupationBornLaw, Measure.sum_apply _ hS, tsum_eq_single n]
  · rw [hAux]; rfl
  · intro m hm
    rw [hOther m hm]
    simp

/-- The physical position law at zero displacement is exactly the Gibbs mixture
of the ordinary normalized occupation vectors used in the simultaneous input. -/
theorem weylDisplacedThermalPosition_zero_eq_idealOccupationPositionLaw (M : SideLength) {β μ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) :
    weylDisplacedThermalPosition M hβ hμ 0 = Measure.sum (fun i : Ideal ↦
      ENNReal.ofReal (displacedThermalWeight M β μ i) • manyChartIdealOccupationPositionLaw M i) := by
  ext S hS
  have hMeas := measurable_weylLabels (fun i ↦ displacedOccupationBornLaw M
    (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement M 0)) i))
  change ((weylOccupationLabelMeasure M β μ).bind (fun i ↦ displacedOccupationBornLaw M
    (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement M 0)) i))) S = _
  rw [Measure.bind_apply hS hMeas.aemeasurable, weylOccupationLabelMeasure, lintegral_sum_measure, Measure.sum_apply _ hS]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (measurable_weylLabels _),
    displacedThermalEigenbasis_noDisplacement, displacedOccupationBornLaw_single, Measure.smul_apply, smul_eq_mul]

end
end BoseEinstein
