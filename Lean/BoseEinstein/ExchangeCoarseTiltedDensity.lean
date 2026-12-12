import BoseEinstein.ExchangeCoarsePhysicalMesh
import BoseEinstein.ExchangeCoarseLocalEnergy
import BoseEinstein.ExchangeFillingPhysicalCollar

/-! The coarse count in the exact static-field cut density. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal

open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

/-- A physical sector representing the tilted cut law has exactly the
corresponding local mass in the canonical one-body spatial density. -/
theorem SectorSpectralTrial.lintegral_canonicalStaticFieldCutOneBodyDensity_eq_count
    {b : Box} {v : Interaction} (U : SectorSpectralTrial b v) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ)
    (hTests : ∀ {G : Configuration b → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
      ∀ {M : ℝ}, (∀ X, G X ≤ M) →
        (∀ (σ : Equiv.Perm (Fin b.particles)) X, G (relabelConfiguration b σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding b v (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T f s))
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∫⁻ x in Q, canonicalStaticFieldCutOneBodyDensity b v T f s x) =
      ENNReal.ofReal (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) := by
  let η := canonicalStaticFieldTiltedLaw b v T f s
  let D := canonicalStaticFieldCutOneBodyDensity b v T f s
  let N (X : Configuration b) := (localNumber Q X : ℝ)
  let X (i : Fin b.particles) (p : CanonicalLoopSample b) := p.2.1.1 i
  have hX (i : Fin b.particles) : Measurable (X i) := (measurable_pi_apply i).comp measurable_snd.fst.fst
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) :=
    isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hfC) (s / T.val)
  have hN : Measurable N := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hQ)
  have hN₀ (z : Configuration b) : 0 ≤ N z := Nat.cast_nonneg _
  have hNC (z : Configuration b) : N z ≤ (b.particles : ℝ) := by
    change (localNumber Q z : ℝ) ≤ (b.particles : ℝ)
    exact_mod_cast (show localNumber Q z ≤ b.particles from by
      simpa only [Fintype.card_fin] using localNumber_le_card Q z)
  have hSym σ z : N (relabelConfiguration b σ z) = N z :=
    congrArg (fun k : ℕ ↦ (k : ℝ)) (localNumber_relabelConfiguration b Q σ z)
  have hInt : Integrable (fun p : CanonicalLoopSample b ↦ N p.2.1.1) η :=
    Integrable.of_bound (hN.comp measurable_snd.fst.fst).aestronglyMeasurable b.particles
      (Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (hN₀ _)).trans_le (hNC p.2.1.1))
  have hCount (p : CanonicalLoopSample b) : ENNReal.ofReal (N p.2.1.1) =
      ∑ i : Fin b.particles, Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i p) := by
    rw [show ENNReal.ofReal (N p.2.1.1) = (localNumber Q p.2.1.1 : ℝ≥0∞) from ENNReal.ofReal_natCast _]
    simp only [localNumber, localCellLabels, Finset.card_filter, Nat.cast_sum, X, indicator_apply, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hLaw : (∑ i, η.map (X i)) = volume.withDensity D :=
    map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hfC hZ s
  change (∫⁻ x in Q, D x) = ENNReal.ofReal (∫ z, N z ∂U.exchangePositionMeasure)
  rw [U.integral_exchangePositionMeasure hN (fun z ↦ (Real.norm_of_nonneg (hN₀ z)).trans_le (hNC z)),
    (hTests hN hN₀ hNC hSym).tsum_eq,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun p ↦ hN₀ p.2.1.1)]
  simp_rw [hCount]
  have hY (i : Fin b.particles) : Measurable (fun p ↦ Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i p)) :=
    (measurable_const.indicator hQ).comp (hX i)
  rw [← withDensity_apply _ hQ, ← hLaw, Measure.finsetSum_apply,
    lintegral_finsetSum _ (fun i _ ↦ hY i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hQ' : Measurable (Q.indicator (1 : Torus b.side → ℝ≥0∞)) := measurable_one.indicator hQ
  rw [← lintegral_indicator_one hQ, lintegral_map hQ' (hX i)]
  rfl

/-- The coarse physical count estimate in one sector gives the weighted
mesh-cell density bound in the form used by sparse pressure. -/
theorem staticFieldCutOneBodyDensity_weighted_mesh_le (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) {m : ℕ} [NeZero m] (cells : Finset (Child m))
    {q D E u count : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E) (hu : 0 < u)
    (hMass : (∫⁻ x in exchangeCoarseMeshRegion b.side cells, canonicalStaticFieldCutOneBodyDensity b v T f s x) =
      ENNReal.ofReal count)
    (hCount : count ≤ D * ((cells.card : ℝ) * torusMeshWidth b.side m ^ 3 + E / u)) :
    (∑ c ∈ cells, ∫⁻ x in torusMeshCell b.side c,
      ENNReal.ofReal q * canonicalStaticFieldCutOneBodyDensity b v T f s x) ≤
        (cells.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
          ENNReal.ofReal (D * (q * E / u)) := by
  let V := torusMeshWidth b.side m ^ 3
  have hV : 0 ≤ V := pow_nonneg (div_nonneg b.side.property.le (Nat.cast_nonneg _)) 3
  have hEnergy : 0 ≤ D * (q * E / u) := by positivity
  have hSize : 0 ≤ (cells.card : ℝ) * (D * V) := by positivity
  change _ ≤ (cells.card : ℝ≥0∞) * ENNReal.ofReal (D * V) + ENNReal.ofReal (D * (q * E / u))
  rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_torusMeshCell b.side (NeZero.pos m) hij)
    (fun i _ ↦ measurableSet_torusMeshCell b.side i)]
  change (∫⁻ x in exchangeCoarseMeshRegion b.side cells, ENNReal.ofReal q *
    canonicalStaticFieldCutOneBodyDensity b v T f s x) ≤ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hMass, ← ENNReal.ofReal_mul hq,
    ← ENNReal.ofReal_natCast cells.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg cells.card),
    ← ENNReal.ofReal_add hSize hEnergy]
  apply ENNReal.ofReal_le_ofReal
  have hVol : q * ((cells.card : ℝ) * (D * V)) ≤ (cells.card : ℝ) * (D * V) :=
    mul_le_of_le_one_left hSize hq₁
  calc
    _ ≤ q * (D * ((cells.card : ℝ) * V + E / u)) := mul_le_mul_of_nonneg_left hCount hq
    _ = q * ((cells.card : ℝ) * (D * V)) + D * (q * E / u) := by ring
    _ ≤ _ := add_le_add hVol le_rfl

/-- The coarse bound for all attractive hard-sphere sectors follows from
the local multiple-occupancy estimate in each realized physical sector.
Zero-partition sectors contribute zero to the weighted density. -/
theorem exists_staticFieldCutOneBodyDensity_attractive_hardSphere_coarse_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ l₀ D : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ D ∧
    ∀ (b : Box) (a : SideLength) (T : Temperature) {f : Torus b.side → ℝ}, Measurable f →
      (∀ᵐ x ∂volume, ContinuousAt f x) → (∀ x, 0 ≤ f x) → ∀ {C : ℝ}, (∀ x, f x ≤ C) →
      ∀ μ : ℝ, 0 < interactionPartitionFunction b (.hardSphere a) T →
      (∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T →
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {m : ℕ} [NeZero m] {u K : ℝ}, 0 < u → 1 ≤ K → K ≤ torusMeshWidth b.side m →
      torusMeshWidth b.side m ≤ 2 * K → u * K ^ 3 = K →
      let n := exchangeCoarseMeshSubdivision b.side m l₀
      let l := torusMeshWidth b.side (m * n)
      let q := staticFieldSectorWeight b (.hardSphere a) T f 1 μ
      let E := staticFieldSectorExcess b (.hardSphere a) T f 1 μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          μ * ((b.particles : ℝ) - j.val) →
        ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
        (u / l ^ 3) * (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
          ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) ≤
          C₀ * (E j + (cells.card : ℝ) * K / l + u * ∫ X,
            (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂U.exchangePositionMeasure)) →
      ∀ (j : Fin (b.particles + 1)) (cells : Finset (Child m)),
        (∑ c ∈ cells, ∫⁻ x in torusMeshCell b.side c, ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T f 1 x) ≤
          (cells.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
            ENNReal.ofReal (D * (q j * E j / u)) := by
  obtain ⟨l₀, D, hl₀, hl₁, hD, hCoarse⟩ := exists_exchangeCoarseMesh_integral_localNumber_le hC₀
  refine ⟨l₀, D, hl₀, hl₁, hD, ?_⟩
  intro b a T f hf hCont hf₀ C hfC μ hZ hSupport m _ u K hu hK hWidth hWidth' hScale n l q E hMulti j cells
  let v := Interaction.hardSphere a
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
  have hProb : IsProbabilityMeasure U.exchangePositionMeasure :=
    instIsProbabilityMeasureConfigurationExchangePositionMeasure U
  have hCount := @hCoarse b.side m _ (Fin (b.withParticles j).particles) _
    U.exchangePositionMeasure hProb u K (E j) hu hK hWidth hWidth' hScale hE
    (hMulti j U hU) cells
  exact staticFieldCutOneBodyDensity_weighted_mesh_le (b.withParticles j) v T f 1 cells hq.1.le hq.2 hD hE hu
    (U.lintegral_canonicalStaticFieldCutOneBodyDensity_eq_count T hf hfAbs hZj 1 hTests
      (measurableSet_exchangeCoarseMeshRegion b.side cells)) hCount

private theorem FockSpectralTrial.localGridPairEnergyMean_hardSphere_eq_zero {H a : SideLength}
    (s : FockSpectralTrial H (.hardSphere a)) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    s.localGridPairEnergyMean base l I = 0 := by
  unfold FockSpectralTrial.localGridPairEnergyMean
  have hZero (n : ℕ) : s.weightedSectorObservable (fun _ t ↦ t.localGridPairEnergyMean base l I) n = 0 := by
    unfold FockSpectralTrial.weightedSectorObservable
    split <;> simp [SectorSpectralTrial.localGridPairEnergyMean, localTorusGridPairEnergy]
  simp_rw [hZero, tsum_zero]

/-- The hard-sphere weighted coarse density bound from physical auxiliary
outputs at mass `u`. Only their plateau readout and the reference-defect
budget are needed, since the hard-sphere pair-energy term vanishes. -/
theorem exists_staticFieldCutOneBodyDensity_attractive_hardSphere_coarse_le_of_auxiliaryDefect
    {β₀ D : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ l₀ D' u₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ D' ∧ 0 < u₀ ∧
    ∀ (b : Box) (a H : SideLength) (T : Temperature) {f : Torus b.side → ℝ}, Measurable f →
      (∀ᵐ x ∂volume, ContinuousAt f x) → (∀ x, 0 ≤ f x) → ∀ {C : ℝ}, (∀ x, f x ≤ C) →
      ∀ μ : ℝ, 0 < interactionPartitionFunction b (.hardSphere a) T →
      (∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T →
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {m : ℕ} [NeZero m] {u K β : ℝ}, H.val = 24 * K → 0 < u → u ≤ u₀ →
      u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 → u ≤ a.val → β₀ ≤ β →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 3 = K →
      let d := torusMeshWidth b.side m
      let n := exchangeCoarseMeshSubdivision b.side m l₀
      let l := torusMeshWidth b.side (m * n)
      let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
      let q := staticFieldSectorWeight b (.hardSphere a) T f 1 μ
      let E := staticFieldSectorExcess b (.hardSphere a) T f 1 μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          μ * ((b.particles : ℝ) - j.val) →
        ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
          ∃ auxiliary : Child m → FockSpectralTrial H (.hardSphere a),
            (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) ∧
            (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
              ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) =
                ∑ j ∈ cells, (auxiliary j).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
            (∑ j' ∈ cells, (auxiliary j').massiveReferenceDefect β u) ≤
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
    (instIsProbabilityMeasureConfigurationExchangePositionMeasure U) v u K (E j) β hH hu hu' hul
    (by simpa only [div_eq_mul_inv, one_mul] using hRad) hβ hK hWidth hWidth' hScale hE
    (hardSphereLocalComparisonProfile_compatible a ha) (by
      intro hn s hs
      obtain ⟨auxiliary, hEnergy, hPlateau, hDefect⟩ := hAux j U hU hn s hs
      exact ⟨auxiliary, hEnergy, hPlateau, by simpa only [FockSpectralTrial.localGridPairEnergyMean_hardSphere_eq_zero,
        zero_add] using hDefect⟩) cells
  exact staticFieldCutOneBodyDensity_weighted_mesh_le (b.withParticles j) v T f 1 cells hq.1.le hq.2 hD' hE hu
    (U.lintegral_canonicalStaticFieldCutOneBodyDensity_eq_count T hf hfAbs hZj 1 hTests
      (measurableSet_exchangeCoarseMeshRegion b.side cells)) hCount

end
end BoseEinstein
