import BoseEinstein.ExchangeCoarseTranslatedMultiple
import BoseEinstein.SparseFieldActiveGibbsState
import BoseEinstein.SparseFieldBoundedActiveGibbs
import BoseEinstein.CanonicalExchangeWeightedOccupancy

/-! The original cut of the repulsive Gibbs state has the same microscopic counts as the spectral input. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

/-- The exact canonical cut and the spectral position law agree on each
bounded symmetric observable. -/
def SectorSpectralTrial.RepresentsExchangeCut {b : Box} {v : Interaction}
    (U : SectorSpectralTrial b v) (η : Measure (CanonicalLoopSample b)) : Prop :=
  ∀ {G : Configuration b → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
    ∀ {L : ℝ}, (∀ X, G X ≤ L) →
    (∀ (σ : Equiv.Perm (Fin b.particles)) X, G (relabelConfiguration b σ X) = G X) →
    HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding b v (U.state i)).val X‖ ^ 2)
      (∫ p, G p.2.1.1 ∂η)

/-- The cut measure is always that of the original field, with exactly the
same free-energy excess in the represented trial. -/
theorem exists_repulsiveGibbsTrial_representsExchangeCut (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwAbs : ∀ x, |w x| ≤ C) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) :
    ∃ U : SectorSpectralTrial (b.withParticles j) v,
      staticFieldSectorExcess b v T w (-1) μ j = U.energy - T.val * U.entropy -
        canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) ∧
      U.RepresentsExchangeCut (canonicalStaticFieldTiltedLaw (b.withParticles j) v T w (-1)) := by
  cases v with
  | bounded a =>
    exact exists_staticFieldSectorBoundedRepulsiveGibbsTrial b a T hw hCont hw₀ hwAbs zero_le_one μ j hZj
  | hardSphere a =>
    exact exists_staticFieldSectorRepulsiveGibbsTrial b a T hw hCont hw₀ hwAbs zero_le_one μ j hZj

private theorem SectorSpectralTrial.integral_exchangePositionMeasure_eq_tiltedCut
    {b : Box} {v : Interaction} (U : SectorSpectralTrial b v)
    (η : Measure (CanonicalLoopSample b)) (hCut : U.RepresentsExchangeCut η)
    {G : Configuration b → ℝ} (hG : Measurable G) (hG₀ : ∀ X, 0 ≤ G X)
    {L : ℝ} (hL : ∀ X, G X ≤ L)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, G (relabelConfiguration b σ X) = G X) :
    (∫ X, G X ∂U.exchangePositionMeasure) =
      ∫ X, G X ∂η.map (fun p ↦ p.2.1.1) := by
  rw [U.integral_exchangePositionMeasure hG (fun X ↦ (Real.norm_of_nonneg (hG₀ X)).trans_le (hL X)),
    (hCut hG hG₀ hL hSym).tsum_eq]
  have hCutMap : Measurable (fun p : CanonicalLoopSample b ↦ p.2.1.1) := measurable_snd.fst.fst
  exact (integral_map hCutMap.aemeasurable hG.aestronglyMeasurable).symm

/-- Both physical count observables transfer directly to the original
tilted Gibbs cut, including when the tested set is translated. -/
theorem SectorSpectralTrial.exchangePositionCount_eq_tiltedCut
    {b : Box} {v : Interaction} (U : SectorSpectralTrial b v)
    (η : Measure (CanonicalLoopSample b)) (hCut : U.RepresentsExchangeCut η)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) =
        (∫ X, (localNumber Q X : ℝ) ∂η.map (fun p ↦ p.2.1.1)) ∧
    (∫ X, (localMultipleCount Q X : ℝ) ∂U.exchangePositionMeasure) =
        (∫ X, (localMultipleCount Q X : ℝ) ∂η.map (fun p ↦ p.2.1.1)) := by
  have hN (X : Configuration b) : (localNumber Q X : ℝ) ≤ b.particles := by
    exact_mod_cast (localNumber_le_card Q X).trans_eq (Fintype.card_fin b.particles)
  constructor
  · apply U.integral_exchangePositionMeasure_eq_tiltedCut η hCut
    · exact (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hQ)
    · exact fun _ ↦ Nat.cast_nonneg _
    · exact hN
    · intro σ X
      rw [localNumber_relabelConfiguration b Q σ X]
  · apply U.integral_exchangePositionMeasure_eq_tiltedCut η hCut
    · exact measurable_localMultipleCount_real hQ
    · exact fun _ ↦ Nat.cast_nonneg _
    · intro X
      exact (Nat.cast_le.mpr (localMultipleCount_le_localNumber Q X)).trans (hN X)
    · intro σ X
      have h := localNumber_relabelConfiguration b Q σ X
      change (localCellLabels Q (relabelConfiguration b σ X)).card = (localCellLabels Q X).card at h
      rw [localMultipleCount, localMultipleCount, h]

/-- The complete exact plateau and rough-defect witness transfers to the
original tilted cutoff measure with the same auxiliary Fock outputs. -/
theorem SectorSpectralTrial.exchangeCoarseTranslatedAuxiliary_tiltedCut
    {b : Box} {v : Interaction} (U : SectorSpectralTrial b v)
    (η : Measure (CanonicalLoopSample b)) (hCut : U.RepresentsExchangeCut η)
    (H : SideLength) (vAux : Interaction) {m : ℕ} (K E β u nominal D : ℝ)
    (z : Torus b.side) (s : Finset (Child m)) (hn : 0 < exchangeCoarseMeshSubdivision b.side m nominal)
    (hAux : ExchangeCoarseTranslatedAuxiliary b.side H U.exchangePositionMeasure vAux K E β u nominal D z s hn) :
    ExchangeCoarseTranslatedAuxiliary b.side H (η.map (fun p ↦ p.2.1.1)) vAux K E β u nominal D z s hn := by
  obtain ⟨A, hEnergy, hRead, hDefect⟩ := hAux
  have hMultiple (i : Child (m * exchangeCoarseMeshSubdivision b.side m nominal)) :=
    (U.exchangePositionCount_eq_tiltedCut η hCut
      (measurableSet_exchangeCoarseTranslatedRegion b.side z (measurableSet_torusMeshCell b.side i))).2
  have hCount := (U.exchangePositionCount_eq_tiltedCut η hCut
    (measurableSet_exchangeCoarseTranslatedRegion b.side z (measurableSet_exchangeCoarseMeshEnlarged b.side s K))).1
  simp_rw [hMultiple] at hRead
  rw [hCount] at hDefect
  exact ⟨A, hEnergy, hRead, hDefect⟩

end
end BoseEinstein
