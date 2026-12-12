import BoseEinstein.SparseProbeBoundedColdQuarterDiscard
import BoseEinstein.SparseProbeRetainedSupply

/-! The original coarse occupation gives exactly the normalized source mass. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The integrated physical mass of the coarse cut equals its terminal
occupation mean in the same tilted sector. -/
theorem ofReal_integral_canonicalTerminalCount_tilted_eq_cutMass
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {U : Set (Torus b.side)} (hU : MeasurableSet U) :
    ENNReal.ofReal (∫ p, canonicalTerminalCount b U (fun _ ↦ univ) p
      ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      ∫⁻ x in U, canonicalStaticFieldCutOneBodyDensity b v T w (-1) x := by
  let law := canonicalStaticFieldTiltedLaw b v T w (-1)
  let D := canonicalStaticFieldCutOneBodyDensity b v T w (-1)
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure law := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation b T hw) (abs_canonicalStaticFieldOccupation_le b T hwC) _
  have hD : Measurable D := Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hw (-1)).comp
      (splitRootConfiguration b j).symm.measurable).lintegral_prod_right'
  have hTotal : (∫⁻ x, D x) = b.particles := by
    rw [← show ((volume : Measure (Torus b.side)).withDensity D) univ = ∫⁻ x, D x by
      rw [withDensity_apply D MeasurableSet.univ, Measure.restrict_univ]]
    have hMeasure := map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hw hwC hZ (-1)
    change (∑ j : Fin b.particles, law.map (fun p : CanonicalLoopSample b ↦ p.2.1.1 j)) = volume.withDensity D at hMeasure
    rw [← hMeasure, Measure.finsetSum_apply]
    have hOne (j : Fin b.particles) : (law.map (fun p : CanonicalLoopSample b ↦ p.2.1.1 j)) univ = 1 := by
      have h : Measurable (fun p : CanonicalLoopSample b ↦ p.2.1.1 j) := (measurable_pi_apply j).comp measurable_snd.fst.fst
      rw [Measure.map_apply h MeasurableSet.univ, preimage_univ, measure_univ]
    simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  have hFinite : (∫⁻ x, D x) ≠ ∞ := hTotal ▸ ENNReal.natCast_ne_top b.particles
  have hAefin : ∀ᵐ x ∂((volume : Measure (Torus b.side)).restrict U), D x ≠ ∞ :=
    (ae_lt_top hD hFinite).filter_mono (ae_mono Measure.restrict_le_self) |>.mono fun _ h ↦ h.ne
  have hInt := integrable_toReal_of_lintegral_ne_top (μ := (volume : Measure (Torus b.side)).restrict U) hD.aemeasurable
    (ne_top_of_le_ne_top hFinite (lintegral_mono' Measure.restrict_le_self le_rfl))
  rw [integral_canonicalTerminalCount_tilted_eq_cutDensity b v T hZ hw hwC (-1) hU,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr_ae (hAefin.mono fun _ hx ↦ ENNReal.ofReal_toReal hx)

/-- The original selected coarse cubes and their balanced quarter copies
read exactly the original terminal filling, before anchor rejection. -/
theorem quarterRetainedRootMean_roundedCold_coarse_eq_terminalCount
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2)
    {m p : ℕ} (hp : 0 < p) (coarse : Finset (Child p)) [Nonempty coarse]
    {Q : Type*} [Fintype Q] (sites : coarse × Q ↪ Child m)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C) :
    let S := Finset.univ.map sites
    ∃ home : Child m → coarse, (∀ i q, home (sites (i, q)) = i) ∧
      (∀ i, (S.filter (fun j ↦ home j = i)).card = Fintype.card Q) ∧
      quarterRetainedRootMean b v T l ht S w
        (fun _ _ root i ↦ staticProbeRootProbeIndicator b root (torusMeshCell b.side (home i).val)) (fun _ _ _ _ _ ↦ 1) =
      (Fintype.card Q : ℝ≥0∞) * ENNReal.ofReal (∫ p, canonicalTerminalCount b (exchangeCoarseMeshRegion b.side coarse)
        (fun _ ↦ univ) p ∂canonicalStaticFieldTiltedLaw b v T w (-1)) := by
  intro S
  obtain ⟨home, hHome, hCopies⟩ := exists_coldQuarterHome_of_sites sites
  refine ⟨home, hHome, ?_, ?_⟩
  · intro i
    convert hCopies i using 1
    congr 1
    ext x
    simp only [S, Finset.mem_filter]
  let D (i : coarse) := torusMeshCell b.side i.val
  have hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := fun i j hne ↦
    pairwise_disjoint_torusMeshCell b.side hp (fun heq ↦ hne (Subtype.ext heq))
  have hUnion : (⋃ i : coarse, D i) = exchangeCoarseMeshRegion b.side coarse := by
    unfold D exchangeCoarseMeshRegion
    exact iUnion_subtype _ _
  have hExact := quarterRetainedRootMean_balanced_eq_coarseCutMass b v T hZ hl ht hClock S home D
    (fun i ↦ measurableSet_torusMeshCell b.side i.val) hDisj (Fintype.card Q) (fun i ↦ by convert hCopies i using 1) hw hwC
  rw [hUnion, ← ofReal_integral_canonicalTerminalCount_tilted_eq_cutMass b v T hZ hw hwC
    (measurableSet_exchangeCoarseMeshRegion b.side coarse)] at hExact
  exact hExact

end
end BoseEinstein
