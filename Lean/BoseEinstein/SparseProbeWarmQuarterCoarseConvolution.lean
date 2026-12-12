import BoseEinstein.SparseFieldHardSphereQuarterWideCaps
import BoseEinstein.SparseProbeBathDensityCap

/-! A common-translate density cap integrates over the same coarse cells. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry
open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact
open private measurable_wholePeriodCutDensity from BoseEinstein.SparseFieldWholePeriodDensitySmoothing

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Translating each selected mesh cell back to its center gives one common
integration window of volume equal to a physical coarse cell. -/
theorem lintegral_sparseProbeWarm_coarseConvolution_le (L : SideLength) {m : ℕ} (hm : 0 < m)
    (coarse : Finset (Child m)) {t : ℝ} (ht : 0 < t) {D : Torus L → ℝ≥0∞} (hD : Measurable D)
    (A : ℝ≥0∞) (hCap : ∀ᵐ z ∂(volume : Measure (Torus L)),
      (∑ i : coarse, D (z + torusMeshCenter L i.val)) ≤ (coarse.card : ℝ≥0∞) * A) :
    (∫⁻ x in exchangeCoarseMeshRegion L coarse, ∫⁻ y, freeTorusHeatKernel L t x y * D y) ≤
      (coarse.card : ℝ≥0∞) * ENNReal.ofReal (torusMeshWidth L m ^ 3) * A := by
  let c (i : coarse) := torusMeshCenter L i.val
  let H := torusMeshWidth L m
  let C : Set (Torus L) := univ.pi (fun _ ↦ Metric.closedBall (0 : AddCircle L.val) (H / 2))
  let f (x : Torus L) := ∫⁻ y, freeTorusHeatKernel L t x y * D y
  have hF : Measurable f := ((measurable_freeTorusHeatKernel L t).mul
    (hD.comp measurable_snd)).lintegral_prod_right'
  have hC : MeasurableSet C := MeasurableSet.pi (to_countable _) (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hH : 0 ≤ H := div_nonneg L.property.le (Nat.cast_nonneg _)
  have hHL : H ≤ L.val := div_le_self L.property.le (by exact_mod_cast hm)
  have hVol : volume C = ENNReal.ofReal (H ^ 3) := by
    change (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))) C = _
    rw [show C = univ.pi (fun _ : Fin 3 ↦ Metric.closedBall (0 : AddCircle L.val) (H / 2)) from rfl,
      Measure.pi_pi]
    simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show 2 * (H / 2) = H by ring, min_eq_right hHL, ENNReal.ofReal_pow hH]
  have hCentered (i : coarse) {z : Torus L} (hz : z + c i ∈ torusMeshCell L i.val) : z ∈ C := by
    apply mem_univ_pi.mpr
    intro j
    apply Metric.mem_closedBall.mpr
    have h := coordinateDist_meshCenter_le_of_mem_cell L i.val hz j
    change dist (c i j) (z j + c i j) ≤ H / 2 at h
    rw [dist_comm, dist_eq_norm, add_sub_cancel_right] at h
    simpa only [dist_zero_right] using h
  have hEach (i : coarse) : (∫⁻ x in torusMeshCell L i.val, f x) ≤ ∫⁻ z in C, f (z + c i) := by
    have hCell := measurableSet_torusMeshCell L i.val
    rw [← lintegral_indicator hCell, ← lintegral_indicator hC,
      ← (measurePreserving_torus_add_right L (c i)).lintegral_comp (hF.indicator hCell)]
    apply lintegral_mono
    intro z
    change (torusMeshCell L i.val).indicator f (z + c i) ≤ C.indicator (fun z ↦ f (z + c i)) z
    by_cases hz : z + c i ∈ torusMeshCell L i.val
    · rw [indicator_of_mem hz, indicator_of_mem (hCentered i hz)]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hSum (z : Torus L) : (∑ i : coarse, f (z + c i)) ≤ (coarse.card : ℝ≥0∞) * A :=
    sparseProbe_sum_smoothedDensity_le L ht c hD _ hCap z
  have hDisj : (↑coarse : Set (Child m)).PairwiseDisjoint (torusMeshCell L) :=
    (pairwise_disjoint_torusMeshCell L hm).set_pairwise _
  calc
    _ = ∑ i ∈ coarse, ∫⁻ x in torusMeshCell L i, f x :=
      lintegral_biUnion_finset hDisj (fun i _ ↦ measurableSet_torusMeshCell L i) f
    _ = ∑ i : coarse, ∫⁻ x in torusMeshCell L i.val, f x := (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ i : coarse, ∫⁻ z in C, f (z + c i) := Finset.sum_le_sum fun i _ ↦ hEach i
    _ = ∫⁻ z in C, ∑ i : coarse, f (z + c i) :=
      (lintegral_finsetSum _ (fun i _ ↦ hF.comp (measurable_id.add_const (c i)))).symm
    _ ≤ ∫⁻ _ in C, (coarse.card : ℝ≥0∞) * A := lintegral_mono hSum
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, hVol]; ac_rfl

/-- The wide cap supplies the normalized residual density on the very same
coarse mesh, uniformly at every positive heat time. -/
theorem SparseProbeQuarterWideDensityCaps.lintegral_sparseProbeWarm_coarseConvolution_le
    (b : Box) (a : SideLength) (T : Temperature) {m n : ℕ} (hm : 0 < m)
    (S : Finset (Child n)) (coarse : Finset (Child m)) {ε μ distance A : ℝ}
    (hDistance : 0 ≤ distance)
    (hCap : SparseProbeQuarterWideDensityCaps b a T S ε μ distance
      (fun i : coarse ↦ torusMeshCenter b.side i.val) A)
    (j : Fin (b.particles + 1)) {t : ℝ} (ht : 0 < t) :
    let w := sparseProbeQuarterField b.side S ε
    let v := Interaction.hardSphere a
    let D (x : Torus b.side) := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ j) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
    (∫⁻ x in exchangeCoarseMeshRegion b.side coarse, ∫⁻ y, freeTorusHeatKernel b.side t x y * D y) ≤
      (coarse.card : ℝ≥0∞) * ENNReal.ofReal (torusMeshWidth b.side m ^ 3) * ENNReal.ofReal A := by
  intro w v D
  have hD : Measurable D := (measurable_wholePeriodCutDensity (b.withParticles j) v T
    (sparseProbeQuarterField_measurable b.side S ε)).const_mul _
  refine BoseEinstein.lintegral_sparseProbeWarm_coarseConvolution_le b.side hm coarse ht hD _ ?_
  have hRef (i : coarse) : torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side i.val) ≤
      distance := by simpa [torusDistance] using hDistance
  simpa only [Fintype.card_coe] using hCap.1 j (fun i : coarse ↦ torusMeshCenter b.side i.val) hRef

end
end BoseEinstein
