import BoseEinstein.DisplacedThermalTrialSpectrum
import BoseEinstein.DisplacedThermalTrialSectors
import BoseEinstein.LocalWeylCore

/-!
# The massive ideal reference displaced in the constant orbital
-/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

/-- The spatial displacement by `√D` has oscillator amplitude `√(D L³)`
in the normalized constant orbital. -/
def constantOrbitalDisplacement (L : SideLength) (D : ℝ) : ℂ :=
  (Real.sqrt (D * L.val ^ 3) : ℂ)

/-- The actual Weyl-displaced massive ideal state of Section 4.1. -/
def weylDisplacedThermalOperator (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    OccupationAmplitudes (ℕ × ExcitedOccupation) →L[ℂ] OccupationAmplitudes (ℕ × ExcitedOccupation) :=
  displacedThermalOperator L hβ hm (oneModeWeyl (constantOrbitalDisplacement L D))

/-- The original Boltzmann weights sum to one in the Weyl-displaced
eigenbasis. The kinetic energy of each shifted vector is the energy of
its excited occupation. -/
theorem weylDisplacedThermalOperator_spectrum (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
    HasSum (displacedThermalWeight L β m) 1 ∧
      ∀ x, weylDisplacedThermalOperator L hβ hm D (B x) = (displacedThermalWeight L β m x : ℂ) • B x ∧
        splitOccupationKineticExpectation L (B x) = ENNReal.ofReal (excitedOccupationKineticEnergy L x.2) := by
  dsimp only
  refine ⟨displacedThermalWeight_hasSum L hβ hm, fun x ↦ ⟨?_, ?_⟩⟩
  · exact displacedThermalOperator_apply_eigenbasis L hβ hm _ x
  · rw [displacedThermalEigenbasis_apply]
    exact splitOccupationKineticExpectation_displaced_single L _ x

end

end BoseEinstein
