import BoseEinstein.ColdCutBoundedPhysicalSparseBound
import BoseEinstein.StaticProbeBoundedAttractiveVariational

/-! # Positive bounded-repulsion cut bound from the thin occupation estimate -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 2600000 in
/-- A uniform sparse attractive-pressure cap controls the actual positive exponential moment at
the bounded-repulsion canonical cut, with the chemical-potential and partition ratio for each bath
sector already included. -/
theorem canonicalBoundedCut_shiftedExp_le_sparsePressure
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
    (hPressure : T.val * Real.log (staticFieldMaxSectorRatio b (.bounded v) T
      (fun x ↦ (ε / r ^ 2) * η x ^ 2) 1 μ) ≤ ε / r ^ 2 * mass)
    {j : ℕ} (hj : j ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b (.bounded v) T μ j) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j) (fun x ↦ η x ^ 2) X))
        ∂canonicalCutLaw (b.withParticles j) (.bounded v) T) ≤ ENNReal.ofReal (Real.exp (2 * t * mass)) := by
  have hηcont : Continuous η := by
    have hQuotient : IsOpenQuotientMap (fun y : Fin 3 → ℝ ↦ fun c ↦ (y c : AddCircle b.side.val)) :=
      IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
    exact hQuotient.continuous_comp_iff.mp hη.continuous
  have hCont : ∀ᵐ x ∂volume, ContinuousAt (fun x ↦ η x ^ 2) x :=
    Filter.Eventually.of_forall (fun _ ↦ (hηcont.pow 2).continuousAt)
  have hCap (x : Torus b.side) : η x ^ 2 ≤ 1 := pow_le_one₀ (hrange x).1 (hrange x).2
  apply canonicalBoundedCut_shiftedExp_le_of_sparseOccupation b v T hZ hZj μ hSupport
    hm hη hrange hK₀ hK hε hr ht hSmall ?_ hj
  intro l hl s
  exact s.staticCutMoment_le_of_boundedSparsePressure b v T hZ hl
    (hm.pow_const 2) hCont (fun _ ↦ sq_nonneg _) hCap μ hε hr hPressure

end
end BoseEinstein
