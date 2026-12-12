import BoseEinstein.OpenArmCanonicalSubperiodTaggedDeletionMass
import BoseEinstein.OpenArmCanonicalSubperiodDiagonalSupply

/-! # Physical mass of the retained diagonal deletion law -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

/-- The surviving mark density supplies mass directly to the physical
tagged deletion law, with the exact losses from positive selection. -/
theorem canonicalSubperiodTaggedDeletionMeasure_lower_of_survivingDensity {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : SubperiodSplitArm b)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (hVol : 0 < (volume : Measure (Torus b.side)).real Q)
    (hRange : confinementRange v ≤ radius) (hRadius : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hqHalf : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ x ∈ Q, ∀ (i : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
      (F : Finset (Fin b.particles)) (hF : i ∉ F),
      SubperiodSplitDeficitBoundAE b i v l hr τ σ F hF radius regularity clearance anchorCap
        visitorCap baseline fill ε x x)
    {ρ : ℝ} (hSupply : ρ ≤ canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance
      anchorCap visitorCap l hr baseline fill Q) :
    ENNReal.ofReal (1 - 6 * q) * ENNReal.ofReal (ρ * (volume : Measure (Torus b.side)).real Q) ≤
      canonicalSubperiodTaggedDeletionMeasure b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T q Q univ := by
  rw [canonicalSubperiodTaggedDeletionMeasure_univ b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill T hl q Q hQ]
  exact canonicalSubperiodRecordedAffinity_diag_of_survivingDensity_ae b v T radius regularity clearance
    anchorCap visitorCap hl hr hElapsed hZ baseline fill hQ hVol hRange hRadius hε hq hqHalf
    hScale hqSmall hMean hSupply

end
end BoseEinstein
