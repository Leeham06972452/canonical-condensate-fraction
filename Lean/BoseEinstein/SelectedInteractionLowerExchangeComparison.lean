import BoseEinstein.SelectedHardSphereLowerExchangeComparison
import BoseEinstein.SelectedBoundedLowerExchangeComparison

/-! One finite selected lower-exchange certificate for either interaction. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical
noncomputable section

private def SelectedLowerExchangeComparison.increaseCosts
    {H : SideLength} {v : Interaction} {β : ℝ} {hβ : 0 < β} {trial : FockSpectralTrial H v} {sites : ℕ}
    {u slope excess shell coarseCount countCap k d k' d' : ℝ}
    (X : SelectedLowerExchangeComparison hβ trial sites u slope excess shell coarseCount countCap k d)
    (hu : 0 ≤ u) (hShell : 0 ≤ shell) (hk : k ≤ k') (hd : d ≤ d') :
    SelectedLowerExchangeComparison hβ trial sites u slope excess shell coarseCount countCap k' d' :=
  { X with
    kinetic_le := X.kinetic_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hu) hShell)
    discarded_le := X.discarded_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (pow_nonneg hu _)) hShell) }

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The exact selected lower exchange realizes one common finite comparison
with uniform constants for hard spheres and bounded repulsion. -/
theorem exists_selectedInteractionLowerExchangeComparison {A rangeFactor : ℝ}
    (hA : 0 ≤ A) (hRangeFactor : 1 ≤ rangeFactor) :
    ∃ kineticCap ≥ (0 : ℝ), ∀ {D : ℝ} {b : Box} (v : Interaction) (T : Temperature) {K μ slope : ℝ}
    (_ : CanonicalExchangeCoarseUpper D b v T K μ) (_ : 0 ≤ D)
    (_ : 0 < K) (_ : 2 * K ≤ b.side.val) {p : ℕ} (hp : 0 < p)
    (C : Finset (Child p)), C.Nonempty → K ≤ torusMeshWidth b.side p →
    let u := v.scatteringLength
    let β := T.val⁻¹ / rescaledKineticCoefficient
    let hβ := div_pos (inv_pos.mpr T.property) rescaledKineticCoefficient_pos
    confinementRange v ≤ rangeFactor * u → u * K ^ 2 = 1 → u ≤ β → 3 * (rangeFactor * u) ≤ K / 8 →
    slope + u ^ 2 ≤ rescaledKineticCoefficient * μ →
    (∀ n, 0 < interactionPartitionFunction (b.withParticles n) v T →
      rescaledKineticCoefficient * canonicalFreeEnergy b v T +
        slope * ((n : ℝ) - b.particles) - u ^ 2 * |(n : ℝ) - b.particles| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy (b.withParticles n) v T) →
    ∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) v),
    let E := U.canonicalExchangeExcess T μ
    0 ≤ E → E ≤ (C.card : ℝ) * K →
    let M : SideLength := ⟨torusMeshWidth b.side p, div_pos b.side.property (Nat.cast_pos.mpr hp)⟩
    ∀ trial : FockSpectralTrial M v, trial.translationInvariantSpatialMeans →
    Summable trial.weightedSectorEnergy →
    Summable (fun n ↦ trial.numberWeight n * (n : ℝ) ^ 2) →
    trial.meanParticles / M.val ^ 3 ≤ A →
    let D' := 2752 * D
    let shell := (1134 * D' + 378 * A) * ((C.card : ℝ) * M.val ^ 2 * K) + D' * (E / u)
    let coarseCount := ∫ X, (localNumber (exchangeCoarseMeshRegion b.side C) X : ℝ) ∂U.exchangePositionMeasure
    Nonempty (SelectedLowerExchangeComparison (β := β) hβ trial C.card u slope
      (rescaledKineticCoefficient * E) shell coarseCount (28 * D' + A) kineticCap (108 * Real.pi * A * rangeFactor ^ 3)) := by
  obtain ⟨kh, hkh, hHard⟩ := exists_selectedHardSphereLowerExchangeComparison hA
  obtain ⟨kb, _, hBounded⟩ := exists_selectedBoundedLowerExchangeComparison hA hRangeFactor
  refine ⟨max kh kb, hkh.trans (le_max_left _ _), ?_⟩
  intro D b v T K μ slope hUpper hD hK hSide p hp C hC hH u β hβ hRange hScale huβ hSmall
    hμ hSupport j U E hE hBudget M trial hStat hEnergy hSq hDen D' shell coarseCount
  have hu : 0 ≤ u := v.scatteringLength_pos.le
  have hShell : 0 ≤ shell := by dsimp only [shell, D']; positivity
  cases v with
  | hardSphere a =>
    have hSmall' : 3 * u ≤ K / 8 := by
      have h := mul_le_mul_of_nonneg_right hRangeFactor hu
      linarith only [h, hSmall]
    have hFactor : 1 ≤ rangeFactor ^ 3 := one_le_pow₀ hRangeFactor
    have hDiscard : 108 * Real.pi * A ≤ 108 * Real.pi * A * rangeFactor ^ 3 := by
      exact le_mul_of_one_le_right (by positivity) hFactor
    obtain ⟨X⟩ := hHard a T hUpper hD hK hSide hp C hC hH hScale huβ hSmall' hμ hSupport
      j U hE hBudget trial hStat hEnergy hSq hDen
    exact ⟨X.increaseCosts hu hShell (le_max_left _ _) hDiscard⟩
  | bounded a =>
    obtain ⟨X⟩ := hBounded a T hUpper hD hK hSide hp C hC hH hRange hScale huβ hSmall hμ hSupport
      j U hE hBudget trial hStat hEnergy hSq hDen
    exact ⟨X.increaseCosts hu hShell (le_max_right _ _) le_rfl⟩

end
end BoseEinstein
