import BoseEinstein.ColdCutSparseEnvelopeGeneric
import BoseEinstein.ColdCutBoundedStaticPressure

/-! # The sparse positive cut for the two physical interactions -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2200000 in
/-- A sparse attractive-pressure cap at the enlarged scale gives the positive canonical cut
moment for the original distance envelope. -/
theorem canonicalCut_sparseEnvelope_le_sparsePressure {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
    (μ : ℝ) (hSupport : ∀ j ≤ b.particles,
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) v T)
    (z : ι → Torus b.side) {r C ε t mass : ℝ} (hr : 0 < r) (hC : 0 < C) (hε : 0 < ε) (ht : 0 ≤ t)
    (hBroad : ∀ x, sparseTorusEnvelopeReal b.side ((Real.pi / 2) * r) z x ≤ C / Real.exp 1)
    (hSmall : Real.exp 1 * (Real.pi / 2) ^ 2 / ε * (T.val * t * r ^ 2 + (3 * C / 4) * t ^ 2) ≤ 1 / 2)
    (hPressure : let R := (Real.pi / 2) * r
      T.val * Real.log (staticFieldMaxSectorRatio b v T
        (fun x ↦ (ε / R ^ 2) * sparseTorusEnvelopeReal b.side R z x) 1 μ) ≤ ε / R ^ 2 * mass)
    {j : ℕ} (hj : j ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j)
        (sparseTorusEnvelopeReal b.side r z) X)) ∂canonicalCutLaw (b.withParticles j) v T) ≤
        ENNReal.ofReal (Real.exp (2 * Real.exp 1 * t * mass)) := by
  refine canonicalCut_sparseEnvelope_le_of_smooth b v T hZ hZj μ ?_ z hr hC hε ht hBroad hSmall hPressure hj
  intro η hm hη hηrange K hK₀ hK ε' r' t' mass' hε' hr' ht' hSmall' hPressure' j' hj'
  cases v with
  | hardSphere a =>
    exact canonicalHardSphereCut_shiftedExp_le_sparsePressure b a T hZ hZj μ hSupport
      hm hη hηrange hK₀ hK hε' hr' ht' hSmall' hPressure' hj'
  | bounded w =>
    exact canonicalBoundedCut_shiftedExp_le_sparsePressure b w T hZ hZj μ hSupport
      hm hη hηrange hK₀ hK hε' hr' ht' hSmall' hPressure' hj'

end
end BoseEinstein
