import BoseEinstein.ColdNativeUpperSiteBridges

/-! The compact warm-window bridge irregularity event. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped Classical ENNReal Topology

open private coldArcProjectedOscillation_subset_singletonMesh from BoseEinstein.CanonicalColdIrregularBridgeTail
open private goodSiteOscillationTime_pos goodSiteOscillationCutoff_nonneg goodSiteMesh_pos_and_step from BoseEinstein.CanonicalMarkedIrregularMesh
open private singletonMeshOscillation_freeTrajectory_iff from BoseEinstein.SingletonMeshOscillation
open private bridgeEndpointKernel_add_weight from BoseEinstein.CanonicalColdMeshBridgeMoment
open private intervalTime_abs_sub_le from BoseEinstein.CanonicalMarkedIrregularLift

noncomputable section

/-- The exact projected regularity test implies the overlapping oscillation
event at either of the two physical time scales. -/
theorem goodSiteExactProjectedIrregular_subset_coldNativeExtendedIrregular (L : SideLength)
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    goodSiteExactProjectedIrregular L s u ⊆ coldNativeExtendedIrregular L s u := by
  intro ω hω
  simp only [goodSiteExactProjectedIrregular, mem_iUnion, mem_ofPred_eq] at hω
  obtain ⟨j, a, b, hTime, hBad⟩ := hω
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  by_contra h
  have hδ := goodSiteOscillationCutoff_nonneg hu j
  have hτ := goodSiteOscillationTime_pos hu j
  apply hBad.not_ge
  apply intervalDiameter_le a b ω hδ
  intro x y
  by_contra! hDist
  apply h
  refine ⟨intervalTime a b x, intervalTime a b y, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (intervalTime_abs_sub_le a b x y) hs).trans
      (hTime.trans (by linarith only [hτ]))
  · exact (half_le_self hδ).trans_lt hDist

/-- The longer-arm exceptional event has the same pinned Gaussian bound as
the mesh projection on that arm, with the two physical regularity scales. -/
theorem exists_compact_bridgeEndpointKernel_warmExtendedIrregular_le {tMin tMax : ℝ}
    (hMin : 0 < tMin) :
    ∃ (c : ℝ) (M K : ℝ≥0∞), 0 < c ∧ M ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ {t : ℝ}, tMin ≤ t → t ≤ tMax → ∀ (L : SideLength), t ≤ L.val ^ 2 → ∀ {u : ℝ}, 0 < u →
        (∀ j, 2 * goodSiteOscillationTime u j ≤ t) → ∀ e : LabelledEndpoints ⟨1, L⟩,
          bridgeEndpointKernel ⟨1, L⟩ (t + t)
            ((coldNativeExtendedIrregular L (t + t) u).indicator (fun _ ↦ 1)) e ≤
              2 * (K * (coldBridgeIrregularNoiseBound tMax u c M false + coldBridgeIrregularNoiseBound tMax u c M true)) := by
  obtain ⟨c, M, hc, hM, hWiener⟩ := wiener_norm_gaussian_tail
  obtain ⟨D, hD, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let K := ENNReal.ofReal (D / (Real.sqrt tMin) ^ 3)
  refine ⟨c, M, K, hc, hM.ne, ENNReal.ofReal_ne_top, ?_⟩
  intro t htMin htMax L hL u hu hτ e
  have ht : 0 < t := hMin.trans_le htMin
  let B (j : Bool) := coldArcProjectedOscillation L (t + t) (2 * goodSiteOscillationTime u j)
    (goodSiteOscillationCutoff u j / 2)
  let f (j : Bool) : ConfigurationPath 1 L → ℝ≥0∞ := (B j).indicator 1
  have hf (j : Bool) : Measurable (f j) := measurable_const.indicator
    (isOpen_coldArcProjectedOscillation L _ _ _).measurableSet
  have hHeat' (x y : Torus L) : freeTorusHeatKernel L t x y ≤ K := by
    refine (hHeat L ht hL x y).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_of_le_one_right (div_nonneg hD (by positivity))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    exact div_le_div_of_nonneg_left hD (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt htMin) 3)
  have hPoint (ω : ConfigurationPath 1 L) :
      (coldNativeExtendedIrregular L (t + t) u).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ f false ω + f true ω := by
    by_cases h : ω ∈ coldNativeExtendedIrregular L (t + t) u
    · rw [indicator_of_mem h]
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have hB : ω ∈ B j := hj
      cases j
      · change 1 ≤ (B false).indicator 1 ω + f true ω
        rw [indicator_of_mem hB]
        exact le_self_add
      · change 1 ≤ f false ω + (B true).indicator 1 ω
        rw [indicator_of_mem hB]
        exact le_add_self
    · rw [indicator_of_notMem h]
      exact zero_le
  have hEach (j : Bool) : bridgeEndpointKernel ⟨1, L⟩ (t + t) (f j) e ≤
      2 * (K * coldBridgeIrregularNoiseBound t u c M j) := by
    apply bridgeEndpointKernel_coldArcProjectedOscillation_le L ht _ _ K _ hHeat' _ e
    intro X
    let τ := 2 * goodSiteOscillationTime u j
    let δ := goodSiteOscillationCutoff u j
    let m := ⌊t / τ⌋₊
    have htτ : 0 < τ := by dsimp only [τ]; positivity [goodSiteOscillationTime_pos hu j]
    have hd : 0 ≤ δ := goodSiteOscillationCutoff_nonneg hu j
    have hStep := goodSiteMesh_pos_and_step htτ (hτ j)
    have hSub : {w : CoordinatePaths 1 | freeTrajectory 1 L t w X ∈
          coldArcProjectedOscillation L t τ (δ / 2 / 2)} ⊆
        {w : CoordinatePaths 1 | freeTrajectory 1 L t w 0 ∈ singletonMeshOscillation L m (δ / 8)} := by
      intro w hw
      apply (singletonMeshOscillation_freeTrajectory_iff L m t (δ / 8) w X).mp
      rw [show δ / 8 = δ / 2 / 2 / 2 by ring]
      exact coldArcProjectedOscillation_subset_singletonMesh ht htτ (hτ j) (by positivity) hw
    refine (measure_mono hSub).trans ?_
    have hRoot : 0 < 4 * goodSiteOscillationTime u j := by positivity [goodSiteOscillationTime_pos hu j]
    have hBound : t / (m : ℝ) ≤ (Real.sqrt (4 * goodSiteOscillationTime u j)) ^ 2 := by
      rw [Real.sq_sqrt hRoot.le]
      exact hStep.2.trans_eq (by dsimp only [τ]; ring)
    exact coordinateWiener_singletonMeshOscillation_le L hWiener ht (by positivity)
      (Real.sqrt_pos.mpr hRoot) m hStep.1 hBound
  refine (bridgeEndpointKernel_mono_weight ⟨1, L⟩ (t + t) e hPoint).trans ?_
  rw [bridgeEndpointKernel_add_weight _ (add_pos ht ht) e (hf false) (hf true), mul_add, mul_add]
  have hNoise (j : Bool) : coldBridgeIrregularNoiseBound t u c M j ≤
      coldBridgeIrregularNoiseBound tMax u c M j := by
    rw [coldBridgeIrregularNoiseBound_exponent t hu c M j,
      coldBridgeIrregularNoiseBound_exponent tMax hu c M j]
    apply mul_le_mul' _ le_rfl
    exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right htMax
      (by positivity [goodSiteOscillationTime_pos hu j]))
  exact add_le_add ((hEach false).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hNoise false))))
    ((hEach true).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hNoise true))))

end
end BoseEinstein


