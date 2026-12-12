import BoseEinstein.ExchangeCoarseVacuumCutDensity
import BoseEinstein.SparseFieldHardSphereQuarterTranslateCap
import BoseEinstein.SparseFieldActiveGibbsState
import BoseEinstein.ExchangeCoarseHardSphereComparisonAuxiliary

/-! The hard-sphere comparison outputs give the coarse mass of the actual quarter field. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- Auxiliary exchange on a finite union of healing mesh cells.  The states
on the auxiliary tori reproduce the same plateau pair count as the physical
spectral state, with the summed reference defect and local comparison energy. -/
def HardSphereCoarseComparisonAuxiliary {b : Box} {a : SideLength}
    (U : SectorSpectralTrial b (.hardSphere a)) (H : SideLength) (β K l₀ D E : ℝ)
    (m : ℕ) {u : ℝ} (hu : 0 < u) : Prop :=
  let d := torusMeshWidth b.side m
  let n := exchangeCoarseMeshSubdivision b.side m l₀
  let l := torusMeshWidth b.side (m * n)
  let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
  ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
    ∃ auxiliary : Child m → FockSpectralTrial H (.bounded (hardSphereAuxiliaryComparison hu)),
      (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) ∧
      (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
        ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) =
        ∑ i ∈ cells, (auxiliary i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
      (∑ i ∈ cells, ((auxiliary i).localGridPairEnergyMean base l (localSubdivisionFinset n) +
          (auxiliary i).massiveReferenceDefect β u)) ≤
        D * (E + (cells.card : ℝ) * K + u * ∫ X,
          (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂U.exchangePositionMeasure)

set_option maxHeartbeats 3500000 in
/-- Repulsive hard-sphere coarse count from the same native comparison exchange
used for attractive pressure. The tested state is the Gibbs state of the exact
quarter field, and each sector's multiplier is its max-normalized weight. -/
theorem exists_sparseProbeQuarterCoarseMass_of_comparisonAuxiliary
    {β₀ D : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ l₀ D' u₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ D' ∧ 0 < u₀ ∧
      ∀ (b : Box) (a H : SideLength) (T : Temperature)
        (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
        {n m : ℕ} [NeZero m] (S : Finset (Child n)) {ε μ u K : ℝ} (_hε : 0 ≤ ε)
        (_hH : H.val = 24 * K) (hu : 0 < u),
      u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 → u ≤ a.val →
      β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 3 = K →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      let w := sparseProbeQuarterField b.side S ε
      let E := staticFieldSectorExcess b (.hardSphere a) T w (-1) μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
        0 < j.val →
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          μ * ((b.particles : ℝ) - j.val) →
        HardSphereCoarseComparisonAuxiliary U H (T.val⁻¹ / rescaledKineticCoefficient) K l₀ D (E j) m hu) →
      SparseProbeQuarterCoarseMass b a T S ε μ u D' m := by
  obtain ⟨hMeas, hNonneg, ⟨M, hBound⟩, hSupp, hPos⟩ := hardSphereLocalComparisonProfile_data
  obtain ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, hCoarse⟩ :=
    exists_exchangeCoarseMesh_integral_localNumber_le_of_auxiliaryEnergy hardSphereLocalComparisonProfile
      hMeas hNonneg hBound hSupp hPos hβ₀ hD
  refine ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, ?_⟩
  intro b a H T hZ n m _ S ε μ u K hε hH hu hu' hul hRad ha hβ hK hWidth hWidth' hScale hSupport w E hAux
  let v := Interaction.hardSphere a
  let q := staticFieldSectorWeight b v T w (-1) μ
  intro j cells
  by_cases hj : 0 < j.val
  swap
  · have hZero := canonicalStaticFieldCutOneBodyDensity_eq_zero_of_particles_eq_zero
        (b := b.withParticles j) (Nat.eq_zero_of_not_pos hj) (.hardSphere a) T (sparseProbeQuarterField b.side S ε) (-1)
    simp only [hZero, Pi.zero_apply, mul_zero, lintegral_zero, Finset.sum_const_zero, zero_le]
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  have hw₀ : ∀ x, 0 ≤ w x := sparseProbeQuarterField_nonneg b.side S hε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (sparseProbeQuarterField_le b.side S hε x)
  have hZj := wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  obtain ⟨U, hU, hTests⟩ := exists_staticFieldSectorRepulsiveGibbsTrial b a T hw
    (sparseProbeQuarterField_ae_continuousAt b.side S ε) hw₀ hwAbs zero_le_one μ j hZj
  have hq := staticFieldSectorWeight_pos_le_one b v T hw hwAbs (-1) μ j hZ hZj
  have hE := staticFieldSectorExcess_nonneg b v T hw hwAbs (-1) μ j hZj (hSupport j)
  have hCount := @hCoarse b.side H m _ (Fin (b.withParticles j).particles) _ U.exchangePositionMeasure
    (instIsProbabilityMeasureConfigurationExchangePositionMeasure U)
    (.bounded (hardSphereAuxiliaryComparison hu)) u K (E j) (T.val⁻¹ / rescaledKineticCoefficient)
    hH hu hu' hul (by simpa only [div_eq_mul_inv, one_mul] using hRad) hβ hK hWidth hWidth' hScale hE
    (hardSphereAuxiliaryComparison_compatible hu) (hAux j U hj hU) cells
  exact staticFieldCutOneBodyDensity_weighted_mesh_le (b.withParticles j) v T w (-1) cells hq.1.le hq.2 hD' hE hu
    (U.lintegral_canonicalStaticFieldCutOneBodyDensity_eq_count T hw hwAbs hZj (-1) hTests
      (measurableSet_exchangeCoarseMeshRegion b.side cells)) hCount

end
end BoseEinstein
