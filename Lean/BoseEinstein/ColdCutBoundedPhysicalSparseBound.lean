import BoseEinstein.ColdCutPhysicalAbsorption
import BoseEinstein.ColdCutBoundedPhysicalTilt
import BoseEinstein.StaticProbeAttractiveVariational

/-! # Positive bounded-repulsion cut bound from the thin occupation estimate -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 1800000 in
/-- The thin occupation estimate gives the physical bounded-repulsion
positive cut Laplace bound, with the full-period bath ratio included. -/
theorem canonicalBoundedCut_shiftedExp_le_of_sparseOccupation
    (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    (hZj : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.bounded v) T)
    (μ : ℝ) (hSupport : ∀ j ≤ b.particles,
      canonicalFreeEnergy b (.bounded v) T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) (.bounded v) T)
    {η : Torus b.side → ℝ} (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    {ε r mass t : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : 0 ≤ t)
    (hSmall : r ^ 2 / ε * (T.val * t + t ^ 2 * K) ≤ 1 / 2)
    (hOccupation : ∀ j ≤ b.particles, ∀ s : SectorSpectralTrial (b.withParticles j) (.bounded v),
      s.staticCutMoment (fun x ↦ η x ^ 2) ≤ mass + (r ^ 2 / ε) *
        (s.energy - T.val * s.entropy - canonicalFreeEnergy b (.bounded v) T + μ * ((b.particles : ℝ) - j)))
    {j : ℕ} (hj : j ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b (.bounded v) T μ j) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j) (fun x ↦ η x ^ 2) X))
        ∂canonicalCutLaw (b.withParticles j) (.bounded v) T) ≤ ENNReal.ofReal (Real.exp (2 * t * mass)) := by
  let s (l : ℕ) (hl : l ≤ b.particles) :=
    coldBoundedPositiveCutGibbsTrial (b.withParticles l) v T hm hη hrange hK₀ hK ht (hZj l hl)
  let F (l : ℕ) (hl : l ≤ b.particles) := (s l hl).energy - T.val * (s l hl).entropy
  apply canonicalCut_shiftedExp_le_of_physicalTilt b (.bounded v) T hZ hZj μ hSupport hm hrange
    hε hr ht hSmall F ?_ ?_ hj
  · intro l hl
    have hOcc := (coldBoundedPositiveCutGibbsTrial_occupation_hasSum (b.withParticles l) v T
      hm hη hrange hK₀ hK ht (hZj l hl)).tsum_eq
    change (s l hl).staticCutMoment (fun x ↦ η x ^ 2) = _ at hOcc
    rw [← hOcc]
    exact hOccupation l hl (s l hl)
  · intro l hl
    exact coldBoundedPositiveCutGibbsTrial_excessFreeEnergy_le (b.withParticles l) v T hm hη hrange
      hK₀ hK ht (hZj l hl)

end
end BoseEinstein
