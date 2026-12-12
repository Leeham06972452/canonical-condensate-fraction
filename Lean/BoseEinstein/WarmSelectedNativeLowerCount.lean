import BoseEinstein.WarmSelectedNativeLowerCharts

/-! The coarse upper bound on the exact chart regions of the lower exchange. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry
open private norm_addCircle_coe_le_abs from BoseEinstein.TorusUniformMesh

noncomputable section

/-- Moving a chart origin off the native healing mesh preserves a uniform
finite cover, including charts crossing a periodic seam. -/
theorem exists_exchangeCoarseMesh_cover_chartCells
    {I : Type*} (L : SideLength) {m : ℕ} [NeZero m] {K : ℝ}
    (hWidth : K ≤ torusMeshWidth L m) (hWidth' : torusMeshWidth L m ≤ 2 * K)
    (G : Finset I) (o : I → Torus L) :
    ∃ cover : Finset (Child m), cover.card ≤ 344 * G.card ∧
      (⋃ k ∈ G, localExchangeCell L (o k) K) ⊆ exchangeCoarseMeshRegion L cover := by
  let home (i : I) := Classical.choose (exists_mem_torusMeshCell L (NeZero.pos m) (o i))
  have hHome (i : I) : o i ∈ torusMeshCell L (home i) :=
    Classical.choose_spec (exists_mem_torusMeshCell L (NeZero.pos m) (o i))
  obtain ⟨cover, _, hCard, hCover⟩ := exists_exchangeCoarseMesh_cover L (G.image home) hWidth
  refine ⟨cover, hCard.trans (Nat.mul_le_mul_left _ Finset.card_image_le), fun x hx ↦ hCover ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨home i, Finset.mem_image_of_mem home hi, fun j ↦ ?_⟩
  let z := localExchangeLift L (o i) x
  have hz : z ∈ localHalfOpenCube 0 K := hxi
  have hzj := hz j (mem_univ j)
  change 0 ≤ z j ∧ z j < 0 + K at hzj
  have hProj : (z j : AddCircle L.val) + o i j = x j := by
    exact congrFun (localExchangeProject_lift L (o i) x) j
  have hDist : dist (o i j) (x j) ≤ K := by
    rw [dist_comm, ← hProj, dist_eq_norm, add_sub_cancel_right]
    exact (norm_addCircle_coe_le_abs L _).trans (by rw [abs_of_nonneg hzj.1]; linarith only [hzj.2])
  have hA := coordinateDist_meshCenter_le_of_mem_cell L (home i) (hHome i) j
  have h := dist_triangle (torusMeshCenter L (home i) j) (o i j) (x j)
  have hK : 0 ≤ K := by
    have hd : 0 < torusMeshWidth L m := div_pos L.property (Nat.cast_pos.mpr (NeZero.pos m))
    linarith only [hd, hWidth']
  linarith only [hDist, hA, h, hWidth', hK]

/-- The native coarse upper estimate gives a translated healing-chart
bound with one copy of the sector excess. The vacuum sector is automatic. -/
theorem CanonicalExchangeCoarseUpper.integral_localNumber_chartUnion_le
    {I : Type*} {D : ℝ} {b : Box} {v : Interaction} {T : Temperature} {K μ : ℝ}
    (h : CanonicalExchangeCoarseUpper D b v T K μ) (hD : 0 ≤ D) (hK : 0 < K)
    {m : ℕ} (hm : 0 < m) (hWidth : K ≤ torusMeshWidth b.side m) (hWidth' : torusMeshWidth b.side m ≤ 2 * K)
    (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) v)
    (hE : 0 ≤ U.canonicalExchangeExcess T μ) (G : Finset I) (o : I → Torus b.side) :
    (∫ X, (localNumber (⋃ k ∈ G, localExchangeCell b.side (o k) K) X : ℝ) ∂U.exchangePositionMeasure) ≤
      (2752 * D) * ((G.card : ℝ) * K ^ 3 + U.canonicalExchangeExcess T μ / v.scatteringLength) := by
  let Q := ⋃ k ∈ G, localExchangeCell b.side (o k) K
  have hQ : MeasurableSet Q := MeasurableSet.biUnion G.countable_toSet fun k _ ↦
    measurableSet_localExchangeCell b.side (o k) K
  have hEx := div_nonneg hE v.scatteringLength_pos.le
  by_cases hj : 0 < j.val
  swap
  · have hJ : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hj)
    have hCount (X : Configuration (b.withParticles j)) : (localNumber Q X : ℝ) = 0 := by
      have hZero : localNumber Q X ≤ 0 := by
        simpa only [Fintype.card_fin, hJ] using localNumber_le_card Q X
      rw [Nat.eq_zero_of_le_zero hZero, Nat.cast_zero]
    change (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) ≤ _
    simp only [hCount, integral_zero]
    positivity
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : IsProbabilityMeasure U.exchangePositionMeasure :=
    instIsProbabilityMeasureConfigurationExchangePositionMeasure U
  obtain ⟨cover, hCard, hCover⟩ := exists_exchangeCoarseMesh_cover_chartCells b.side hWidth hWidth' G o
  have hMono := exchange_integral_localNumber_mono hQ (measurableSet_exchangeCoarseMeshRegion b.side cover) hCover
    (integrable_const (μ := U.exchangePositionMeasure) (1 : ℝ)) (Eventually.of_forall fun _ ↦ zero_le_one)
  simp only [mul_one] at hMono
  refine hMono.trans ((h hm hWidth hWidth' j hj U cover).trans ?_)
  have hCard' : (cover.card : ℝ) ≤ 344 * (G.card : ℝ) := by exact_mod_cast hCard
  have hVol := mul_le_mul hCard' (pow_le_pow_left₀ (hK.le.trans hWidth) hWidth' 3)
    (pow_nonneg (hK.le.trans hWidth) 3) (by positivity)
  have hVol' : (cover.card : ℝ) * torusMeshWidth b.side m ^ 3 ≤ 2752 * ((G.card : ℝ) * K ^ 3) := by
    refine hVol.trans_eq ?_
    ring
  have h' := mul_le_mul_of_nonneg_left (add_le_add_right hVol' (U.canonicalExchangeExcess T μ / v.scatteringLength)) hD
  linarith only [h', mul_nonneg hD hEx]

/-- Null mesh faces do not alter the actual fixed-sector count. -/
theorem SectorSpectralTrial.integral_localNumber_congr_ae {b : Box} {v : Interaction}
    (U : SectorSpectralTrial b v) {P Q : Set (Torus b.side)}
    (h : P =ᵐ[(volume : Measure (Torus b.side))] Q) :
    (∫ X, (localNumber P X : ℝ) ∂U.exchangePositionMeasure) =
      ∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure := by
  have hAC : U.exchangePositionMeasure ≪ (volume : Measure (Configuration b)) := by
    unfold SectorSpectralTrial.exchangePositionMeasure spectralSpatialMeasure
    intro A hA
    obtain ⟨B, hAB, hB, hB₀⟩ := exists_measurable_superset_of_null hA
    apply measure_mono_null hAB
    rw [Measure.sum_apply _ hB]
    exact ENNReal.tsum_eq_zero.mpr (fun _ ↦ withDensity_absolutelyContinuous _ _ hB₀)
  apply integral_congr_ae
  apply hAC.ae_le
  have hAll : ∀ᵐ X : Configuration b ∂volume, ∀ i, (X i ∈ P) = (X i ∈ Q) := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin b.particles ↦
      (volume : Measure (Torus b.side))) i).ae h
  filter_upwards [hAll] with X hX
  have hLabels : localCellLabels P X = localCellLabels Q X := by
    ext i
    simp only [localCellLabels, Finset.mem_filter, Finset.mem_univ, true_and, hX i]
  simp only [localNumber, hLabels]

/-- The Fock count over the simultaneous native physical charts is the
original canonical terminal count over the selected rounded coarse cubes. -/
theorem exists_exchangeFilling_activeQuarterMeshInput (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) {gain : ℝ} (hGain : 0 ≤ gain)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b v T) :
    let w := sparseProbeQuarterField b.side S gain
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    let B := b.withParticles j
    let E := staticFieldSectorExcess b v T w (-1) μ j
    let η := canonicalStaticFieldTiltedLaw B v T w (-1)
    ∃ U : SectorSpectralTrial B v,
      U.canonicalExchangeExcess T μ = E ∧
      ∀ {p : ℕ} (_hp : 0 < p) (C : Finset (Child p)),
        (∫⁻ X, localExchangePositionCount
          (⋃ i : C, localExchangeCell b.side (lowerExchangeMeshCorner b.side i.val) (torusMeshWidth b.side p))
          X ∂U.asFockTrial.exchangePositionMeasure).toReal =
          ∫ x, canonicalTerminalCount B (exchangeCoarseMeshRegion b.side C) (fun _ ↦ univ) x ∂η := by
  intro w hActive B E η
  obtain ⟨U, hExact, _, hRead, _⟩ := exists_exchangeFilling_activeQuarterPhysicalInput b v T S hGain μ j hZ hActive
  refine ⟨U, hExact, fun {p} hp C ↦ ?_⟩
  have hQ : MeasurableSet (⋃ i : C,
      localExchangeCell b.side (lowerExchangeMeshCorner b.side i.val) (torusMeshWidth b.side p)) :=
    MeasurableSet.iUnion fun c ↦ measurableSet_localExchangeCell _ _ _
  rw [U.toReal_lintegral_asFockTrial_positionCount_eq hQ,
    U.integral_localNumber_congr_ae (lowerExchangeMeshRegion_ae_eq b.side hp C)]
  exact hRead (measurableSet_exchangeCoarseMeshRegion b.side C)

end
end BoseEinstein
