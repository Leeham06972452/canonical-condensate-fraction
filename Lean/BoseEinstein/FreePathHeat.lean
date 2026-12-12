import BoseEinstein.Kinetic
import BoseEinstein.OccupationBasis
import OAI.Analysis.HardSphere.Operators.FreeTransition

/-!
# Brownian motion and the free Fourier multiplier

OpenAI's labelled torus Brownian motion acts diagonally on Fourier
characters. Changing their normalization and grouping them by
occupation gives the free propagation in the physical units.
-/

namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

open OAI.HardSphere in
private theorem fourierEnergy_assignment (b : Box) (k : ModeAssignment b.particles) :
    fourierEnergy b.particles b.side (fun p ↦ k p.1 p.2) =
      occupationKineticEnergy b.side (assignmentOccupation k) := by
  rw [fourierEnergy, occupationKineticEnergy_assignment]
  simp_rw [momentumNorm_sq_eq_sum]
  rw [Fintype.sum_prod_type (fun p : Direction b ↦
    (((2 : ℕ) : ℝ) * Real.pi * (k p.1 p.2 : ℝ) / b.side.val) ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

open OAI.HardSphere in
private theorem configurationFourierBasis_eq_character (b : Box) (k : ModeAssignment b.particles) :
    configurationFourierBasis b k = ((Real.sqrt (b.volume ^ b.particles))⁻¹ : ℝ) •
      characterL2 b.particles b.side (fun p ↦ k p.1 p.2) := by
  apply Lp.ext
  let c := (Real.sqrt (b.volume ^ b.particles))⁻¹
  let f := characterL2 b.particles b.side (fun p ↦ k p.1 p.2)
  filter_upwards [configurationFourierBasis_ae_eq b k,
    Lp.coeFn_smul c f, characterL2_ae b.particles b.side (fun p ↦ k p.1 p.2)]
    with X hX hc hf
  change configurationFourierBasis b k X = (c • f) X
  rw [hX, hc, Pi.smul_apply]
  change f X = configurationCharacter b.particles b.side (fun p ↦ k p.1 p.2) X at hf
  rw [hf, configurationWave_apply]
  rfl

open OAI.HardSphere in
theorem freeTransition_configurationFourierBasis (b : Box) (t : ℝ) (ht : 0 ≤ t)
    (k : ModeAssignment b.particles) :
    freeTransition b.particles b.side t (configurationFourierBasis b k) =
      (Real.exp (-t * occupationKineticEnergy b.side (assignmentOccupation k)) : ℂ) • configurationFourierBasis b k := by
  let c : ℂ := ((Real.sqrt (b.volume ^ b.particles))⁻¹ : ℝ)
  have hc : configurationFourierBasis b k = c • characterL2 b.particles b.side (fun p ↦ k p.1 p.2) :=
    configurationFourierBasis_eq_character b k
  rw [hc, map_smul, freeTransition_character b.particles b.side t ht, fourierEnergy_assignment]
  exact smul_comm _ _ _

open OAI.HardSphere in
theorem freeTransition_occupationWave (b : Box) (t : ℝ) (ht : 0 ≤ t) (n : Occupation b.particles) :
    freeTransition b.particles b.side t (occupationWave b n) =
      (Real.exp (-t * occupationKineticEnergy b.side n) : ℂ) • occupationWave b n := by
  rw [occupationWave, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [freeTransition_configurationFourierBasis b t ht, k.property]

end
end BoseEinstein
