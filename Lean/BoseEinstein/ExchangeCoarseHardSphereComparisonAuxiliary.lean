import BoseEinstein.ExchangeCoarseVacuumCutDensity
import BoseEinstein.ExchangeCoarseTiltedDensity

/-! A bounded local comparison potential for ideal auxiliary outputs of hard-sphere exchange. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal

open private hardSphereLocalStep from BoseEinstein.LocalTorusPhysicalBound

noncomputable section

/-- The auxiliary form-domain parameter uses a bounded step supported strictly inside
the physical hard core. The massive-reference defect reads ideal free energy. -/
def hardSphereAuxiliaryComparison {u : ℝ} (hu : 0 < u) : BoundedRepulsion :=
  hardSphereLocalStep.localTorusScaled hu

theorem hardSphereAuxiliaryComparison_compatible {u : ℝ} (hu : 0 < u) :
    LocalTorusComparisonProfile (.bounded (hardSphereAuxiliaryComparison hu))
      hardSphereLocalComparisonProfile u (1 / 2) :=
  hardSphereLocalStep.localTorusScaled_comparisonProfile hu

/-- Attractive hard-sphere coarse density from the local auxiliary comparison energy,
the auxiliary ideal excess, and exact simultaneous plateau occupancy. -/
theorem exists_staticFieldCutOneBodyDensity_attractive_hardSphere_coarse_le_of_comparisonAuxiliaryDefect
    {β₀ D : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ l₀ D' u₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ D' ∧ 0 < u₀ ∧
    ∀ (b : Box) (a H : SideLength) (T : Temperature) {f : Torus b.side → ℝ}, Measurable f →
      (∀ᵐ x ∂volume, ContinuousAt f x) → (∀ x, 0 ≤ f x) → ∀ {C : ℝ}, (∀ x, f x ≤ C) →
      ∀ μ : ℝ, 0 < interactionPartitionFunction b (.hardSphere a) T →
      (∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T →
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {m : ℕ} [NeZero m] {u K β : ℝ}, H.val = 24 * K → ∀ hu : 0 < u, u ≤ u₀ →
      u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 → u ≤ a.val → β₀ ≤ β →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 3 = K →
      let d := torusMeshWidth b.side m
      let n := exchangeCoarseMeshSubdivision b.side m l₀
      let l := torusMeshWidth b.side (m * n)
      let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
      let q := staticFieldSectorWeight b (.hardSphere a) T f 1 μ
      let E := staticFieldSectorExcess b (.hardSphere a) T f 1 μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
        0 < j.val →
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          μ * ((b.particles : ℝ) - j.val) →
        ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
          ∃ auxiliary : Child m → FockSpectralTrial H (.bounded (hardSphereAuxiliaryComparison hu)),
            (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) ∧
            (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
              ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) =
                ∑ j ∈ cells, (auxiliary j).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
            (∑ j' ∈ cells, ((auxiliary j').localGridPairEnergyMean base l (localSubdivisionFinset n) +
              (auxiliary j').massiveReferenceDefect β u)) ≤
              D * (E j + (cells.card : ℝ) * K + u * ∫ X,
                (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂U.exchangePositionMeasure)) →
      ∀ (j : Fin (b.particles + 1)) (cells : Finset (Child m)),
        (∑ c ∈ cells, ∫⁻ x in torusMeshCell b.side c, ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T f 1 x) ≤
          (cells.card : ℝ≥0∞) * ENNReal.ofReal (D' * d ^ 3) + ENNReal.ofReal (D' * (q j * E j / u)) := by
  obtain ⟨hMeas, hNonneg, ⟨M, hBound⟩, hSupp, hPos⟩ := hardSphereLocalComparisonProfile_data
  obtain ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, hCoarse⟩ :=
    exists_exchangeCoarseMesh_integral_localNumber_le_of_auxiliaryEnergy hardSphereLocalComparisonProfile
      hMeas hNonneg hBound hSupp hPos hβ₀ hD
  refine ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, ?_⟩
  intro b a H T f hf hCont hf₀ C hfC μ hZ hSupport m _ u K β hH hu hu' hul hRad ha hβ hK hWidth hWidth' hScale
    d n l base q E hAux j cells
  let v := Interaction.hardSphere a
  by_cases hj : 0 < j.val
  swap
  · have hZero := canonicalStaticFieldCutOneBodyDensity_eq_zero_of_particles_eq_zero
        (b := b.withParticles j) (Nat.eq_zero_of_not_pos hj) (.hardSphere a) T f 1
    simp only [hZero, Pi.zero_apply, mul_zero, lintegral_zero, Finset.sum_const_zero, zero_le]
  have hfAbs (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  by_cases hZj : 0 < interactionPartitionFunction (b.withParticles j) v T
  swap
  · have hqZero : q j = 0 := by
      unfold q staticFieldSectorWeight
      rw [staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f 1 μ j (le_of_not_gt hZj), zero_div]
    simp only [hqZero, ENNReal.ofReal_zero, zero_mul, lintegral_zero, Finset.sum_const_zero, zero_le]
  obtain ⟨U, hU, hTests⟩ := exists_staticFieldSectorAttractiveGibbsTrial b a T hf hCont hf₀ hfC μ j hZj
  have hq := staticFieldSectorWeight_pos_le_one b v T hf hfAbs 1 μ j hZ hZj
  have hE : 0 ≤ E j := staticFieldSectorExcess_nonneg b v T hf hfAbs 1 μ j hZj (hSupport j hZj)
  have hCount := @hCoarse b.side H m _ (Fin (b.withParticles j).particles) _ U.exchangePositionMeasure
    (instIsProbabilityMeasureConfigurationExchangePositionMeasure U)
    (.bounded (hardSphereAuxiliaryComparison hu)) u K (E j) β hH hu hu' hul
    (by simpa only [div_eq_mul_inv, one_mul] using hRad) hβ hK hWidth hWidth' hScale hE
    (hardSphereAuxiliaryComparison_compatible hu) (fun hn s hs ↦ hAux j U hj hU hn s hs) cells
  exact staticFieldCutOneBodyDensity_weighted_mesh_le (b.withParticles j) v T f 1 cells hq.1.le hq.2 hD' hE hu
    (U.lintegral_canonicalStaticFieldCutOneBodyDensity_eq_count T hf hfAbs hZj 1 hTests
      (measurableSet_exchangeCoarseMeshRegion b.side cells)) hCount


end
end BoseEinstein
