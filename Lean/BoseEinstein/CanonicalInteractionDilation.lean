import BoseEinstein.CanonicalInteractionDilationWeight
import BoseEinstein.EndpointKernel
import BoseEinstein.Rescaling
import BoseEinstein.IdealAnnulus

/-!
# Dilation of the interacting endpoint kernel

The Gaussian duration and the interaction duration are separate parameters
in the rescaled energy units. The winding labels and normalized bridge noise
are preserved under dilation.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

def canonicalDilationEndpoints (b : Box) (s : SideLength) (p : LabelledEndpoints b) :
    LabelledEndpoints (canonicalDilationBox b s) :=
  (canonicalDilationConfiguration b s p.1, canonicalDilationConfiguration b s p.2)

theorem windingDisplacement_canonicalDilation (b : Box) (s : SideLength) (p : LabelledEndpoints b)
    (n : Direction b → ℤ) :
    windingDisplacement (canonicalDilationBox b s) (canonicalDilationEndpoints b s p) n =
      fun j ↦ s.val * windingDisplacement b p n j := by
  funext j
  change liftedCoordinate (canonicalDilationSide b.side s)
      (canonicalDilationCircle b.side s (p.2 j.1 j.2) - canonicalDilationCircle b.side s (p.1 j.1 j.2)) +
        (n j : ℝ) * (s.val * b.side.val) =
      s.val * (liftedCoordinate b.side (p.2 j.1 j.2 - p.1 j.1 j.2) + (n j : ℝ) * b.side.val)
  rw [← canonicalDilationCircle_sub, liftedCoordinate_canonicalDilationCircle]
  ring

private theorem sqrt_canonicalDilationTime (s : SideLength) (t : ℝ) :
    Real.sqrt (2 * (s.val ^ 2 * t)) = s.val * Real.sqrt (2 * t) := by
  rw [show 2 * (s.val ^ 2 * t) = s.val ^ 2 * (2 * t) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq s.property.le]

theorem bridgeTrajectory_canonicalDilation (b : Box) (s : SideLength) (t : ℝ)
    (X : Configuration b) (z : ConfigurationDisplacement b) (β : CoordinatePaths b.particles) :
    bridgeTrajectory (canonicalDilationBox b s) (s.val ^ 2 * t)
      (((fun j ↦ s.val * z j), β), canonicalDilationConfiguration b s X) =
        canonicalDilationPath b s (bridgeTrajectory b t ((z, β), X)) := by
  apply ContinuousMap.ext
  intro u
  funext i j
  change canonicalDilationCircle b.side s (X i j) +
    (((u : ℝ) * (s.val * z (i, j)) + Real.sqrt (2 * (s.val ^ 2 * t)) * β (i, j) u : ℝ) :
      AddCircle (canonicalDilationSide b.side s).val) =
    canonicalDilationCircle b.side s (X i j +
      (((u : ℝ) * z (i, j) + Real.sqrt (2 * t) * β (i, j) u : ℝ) : AddCircle b.side.val))
  rw [canonicalDilationCircle_add, canonicalDilationCircle_coe, sqrt_canonicalDilationTime]
  refine congrArg (fun r : ℝ ↦ canonicalDilationCircle b.side s (X i j) +
    (r : AddCircle (canonicalDilationSide b.side s).val)) ?_
  ring

theorem bridgeWeightAverage_canonicalDilation (b : Box) (v : Interaction) (s A : SideLength) (t : ℝ)
    (X : Configuration b) (z : ConfigurationDisplacement b) :
    bridgeWeightAverage (canonicalDilationBox b s) (s.val ^ 2 * t)
      (interactionPathWeight (canonicalDilationBox b s) (v.canonicalDilation s A) (t / A.val))
      (canonicalDilationConfiguration b s X) (fun j ↦ s.val * z j) =
      bridgeWeightAverage b t (interactionPathWeight b v t) X z := by
  unfold bridgeWeightAverage
  apply lintegral_congr
  intro β
  rw [bridgeTrajectory_canonicalDilation, interactionPathWeight_canonicalDilation]

private theorem gaussianPDF_canonicalDilation (s : SideLength) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    gaussianPDF 0 (2 * (s.val ^ 2 * t)).toNNReal (s.val * z) =
      ENNReal.ofReal s.val⁻¹ * gaussianPDF 0 (2 * t).toNNReal z := by
  have hVar : NNReal.mk (s.val ^ 2)⁻¹ (inv_nonneg.2 (sq_nonneg s.val)) *
      (2 * (s.val ^ 2 * t)).toNNReal = (2 * t).toNNReal := by
    apply Subtype.ext
    change (s.val ^ 2)⁻¹ * ((2 * (s.val ^ 2 * t)).toNNReal : ℝ) = ((2 * t).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    field_simp [s.property.ne']
  simp only [gaussianPDF]
  rw [gaussianPDFReal_mul s.property.ne', hVar, mul_zero, abs_of_pos (inv_pos.2 s.property),
    ENNReal.ofReal_mul (inv_nonneg.2 s.property.le)]

theorem displacementPDF_canonicalDilation (b : Box) (s : SideLength) {t : ℝ} (ht : 0 < t)
    (z : ConfigurationDisplacement b) :
    displacementPDF (canonicalDilationBox b s) (s.val ^ 2 * t) (fun j ↦ s.val * z j) =
      ENNReal.ofReal s.val⁻¹ ^ Fintype.card (Direction b) * displacementPDF b t z := by
  unfold displacementPDF
  simp only [gaussianPDF_canonicalDilation s ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- The density of the interacting endpoint kernel transforms by the inverse
configuration-volume factor. The two scaled durations are supplied separately. -/
theorem bridgeEndpointKernel_canonicalDilation (b : Box) (v : Interaction) (s A : SideLength)
    {t : ℝ} (ht : 0 < t) (p : LabelledEndpoints b) :
    bridgeEndpointKernel (canonicalDilationBox b s) (s.val ^ 2 * t)
      (interactionPathWeight (canonicalDilationBox b s) (v.canonicalDilation s A) (t / A.val))
      (canonicalDilationEndpoints b s p) = ENNReal.ofReal s.val⁻¹ ^ Fintype.card (Direction b) *
        bridgeEndpointKernel b t (interactionPathWeight b v t) p := by
  unfold bridgeEndpointKernel
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [windingDisplacement_canonicalDilation, displacementPDF_canonicalDilation b s ht]
  change (_ * _) * bridgeWeightAverage (canonicalDilationBox b s) (s.val ^ 2 * t) _
      (canonicalDilationConfiguration b s p.1) (fun j ↦ s.val * windingDisplacement b p n j) = _
  rw [bridgeWeightAverage_canonicalDilation, mul_assoc]

/-- The spatial scaling in density units. -/
def densityDilationScale {ρ : ℝ} (hρ : 0 < ρ) : SideLength :=
  ⟨(densityLength ρ)⁻¹, inv_pos.2 (densityLength_pos hρ)⟩

/-- The factor by which the density-unit Hamiltonian multiplies the pulled-back potential. -/
def densityDilationAmplitude {ρ : ℝ} (hρ : 0 < ρ) : SideLength :=
  ⟨rescaledKineticCoefficient * densityLength ρ ^ 2,
    mul_pos rescaledKineticCoefficient_pos (pow_pos (densityLength_pos hρ) _)⟩

theorem canonicalDilationBox_density (b : Box) {ρ : ℝ} (hρ : 0 < ρ) :
    canonicalDilationBox b (densityDilationScale hρ) = scaledBox hρ b := by
  rcases b with ⟨n, L⟩
  suffices h : canonicalDilationSide L (densityDilationScale hρ) =
      ⟨L.val / densityLength ρ, div_pos L.property (densityLength_pos hρ)⟩ from congrArg (Box.mk n) h
  exact Subtype.ext ((mul_comm _ _).trans (div_eq_mul_inv _ _).symm)

theorem densityDilation_clocks {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) :
    (densityDilationScale hρ).val ^ 2 * T.val⁻¹ = rescaledKineticCoefficient * scaledInverseTemperature ρ T ∧
      T.val⁻¹ / (densityDilationAmplitude hρ).val = scaledInverseTemperature ρ T := by
  have hℓ := (densityLength_pos hρ).ne'
  have hπ := Real.pi_pos.ne'
  have hT := T.property.ne'
  constructor
  · unfold densityDilationScale rescaledKineticCoefficient scaledInverseTemperature
    dsimp only
    field_simp [hℓ, hπ, hT]
  · unfold densityDilationAmplitude rescaledKineticCoefficient scaledInverseTemperature
    dsimp only
    field_simp [hℓ, hπ, hT]

/-- The physical labelled kernel in the density-one spatial coordinates and the
manuscript's energy units, retaining all winding branches. -/
theorem bridgeEndpointKernel_densityDilation (b : Box) (v : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (T : Temperature) (p : LabelledEndpoints b) :
    let s := densityDilationScale hρ
    let B := canonicalDilationBox b s
    bridgeEndpointKernel B (rescaledKineticCoefficient * scaledInverseTemperature ρ T)
      (interactionPathWeight B (v.canonicalDilation s (densityDilationAmplitude hρ)) (scaledInverseTemperature ρ T))
      (canonicalDilationEndpoints b s p) = ENNReal.ofReal (densityLength ρ) ^ Fintype.card (Direction b) *
        bridgeEndpointKernel b T.val⁻¹ (interactionPathWeight b v T.val⁻¹) p := by
  dsimp only
  rw [← (densityDilation_clocks hρ T).1, ← (densityDilation_clocks hρ T).2,
    bridgeEndpointKernel_canonicalDilation b v _ _ (inv_pos.2 T.property)]
  simp only [densityDilationScale, inv_inv]

end
end BoseEinstein
