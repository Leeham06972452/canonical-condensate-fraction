import BoseEinstein.CanonicalColdBridgeOscillation

/-! # A small pinned probability for the actual two-scale cold test -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical

open private singletonMeshOscillation_freeTrajectory_iff from BoseEinstein.SingletonMeshOscillation
open private goodSiteOscillationTime_pos goodSiteOscillationCutoff_nonneg goodSiteMesh_pos_and_step
  goodSiteGaussianRatio_eq from BoseEinstein.CanonicalMarkedIrregularMesh
open private bridgeEndpointKernel_add_weight from BoseEinstein.CanonicalColdMeshBridgeMoment

noncomputable section

private theorem coldArcProjectedOscillation_subset_singletonMesh {L : SideLength} {t τ δ : ℝ}
    (ht : 0 < t) (hτ : 0 < τ) (hτt : τ ≤ t) (hδ : 0 ≤ δ) :
    coldArcProjectedOscillation L t τ δ ⊆ singletonMeshOscillation L ⌊t / τ⌋₊ (δ / 2) := by
  rintro ω ⟨a, b, hab, hFar⟩
  by_contra h
  let m := ⌊t / τ⌋₊
  have hm : 0 < m := (goodSiteMesh_pos_and_step hτ hτt).1
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hFloor : (m : ℝ) ≤ t / τ := Nat.floor_le (div_nonneg ht.le hτ.le)
  have hGap : |(a : ℝ) - (b : ℝ)| ≤ 1 / (m : ℝ) := by
    have hFirst : |(a : ℝ) - (b : ℝ)| ≤ τ / t := (le_div_iff₀ ht).mpr (by simpa only [mul_comm t] using hab)
    exact hFirst.trans ((div_le_div_iff₀ ht hm').mpr (by
      simpa only [mul_comm τ (m : ℝ), one_mul] using (le_div_iff₀ hτ).mp hFloor))
  have hNear := projected_distance_le_of_not_mem_singletonMeshOscillation hm (div_nonneg hδ (by norm_num)) h hGap
  exact hFar.not_ge (hNear.trans_eq (by ring))

private theorem singletonMeshOscillation_subset_coldArcProjectedOscillation {L : SideLength} {t τ δ : ℝ}
    (ht : 0 < t) (hτ : 0 < τ) (hτt : τ ≤ t) (hδ : 0 ≤ δ) :
    singletonMeshOscillation L ⌊t / τ⌋₊ δ ⊆ coldArcProjectedOscillation L t (2 * τ) δ := by
  intro ω hω
  let m := ⌊t / τ⌋₊
  change ∃ i : Fin m, δ < intervalDiameter 0 1 (meshSegment i ω) at hω
  obtain ⟨i, hi⟩ := hω
  have hPair : ∃ a b : Time, δ < torusDistance L (ω (meshTime i a) 0) (ω (meshTime i b) 0) := by
    by_contra h
    push Not at h
    apply hi.not_ge
    exact intervalDiameter_le 0 1 (meshSegment i ω) hδ
      (fun a b ↦ h (intervalTime 0 1 a) (intervalTime 0 1 b))
  obtain ⟨a, b, hab⟩ := hPair
  refine ⟨meshTime i a, meshTime i b, ?_, hab⟩
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (goodSiteMesh_pos_and_step hτ hτt).1
  have hstep := (goodSiteMesh_pos_and_step hτ hτt).2
  change t * |(((i : ℕ) : ℝ) + (a : ℝ)) / m - (((i : ℕ) : ℝ) + (b : ℝ)) / m| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos hm]
  calc
    _ = t / (m : ℝ) * |(a : ℝ) - (b : ℝ)| := by ring
    _ ≤ t / (m : ℝ) := mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨by linarith [a.property.1, b.property.2], by linarith [b.property.1, a.property.2]⟩)
    _ ≤ _ := hstep

/-- The explicit short exceptional mass after splitting a bridge into its
two free comparison intervals. The Gaussian powers are those of the
physical cutoffs, with only numerical losses from the mesh overlaps. -/
def coldBridgeIrregularNoiseBound (t u c : ℝ) (M : ℝ≥0∞) (j : Bool) : ℝ≥0∞ :=
  (⌊t / (2 * goodSiteOscillationTime u j)⌋₊ : ℝ≥0∞) *
    (3 * M * ENNReal.ofReal (Real.exp (-c *
      ((goodSiteOscillationCutoff u j / 8) / Real.sqrt (4 * goodSiteOscillationTime u j) / 36) ^ 2)))

theorem coldBridgeIrregularNoiseBound_exponent (t : ℝ) {u : ℝ} (hu : 0 < u)
    (c : ℝ) (M : ℝ≥0∞) (j : Bool) :
    coldBridgeIrregularNoiseBound t u c M j =
      (⌊t / (2 * goodSiteOscillationTime u j)⌋₊ : ℝ≥0∞) *
        (3 * M * ENNReal.ofReal (Real.exp (-(c / 32) *
          (if j then u ^ (-(3 / 20) : ℝ) / 10368 else u ^ (-(1 / 8) : ℝ) / 1036800)))) := by
  have hτ := goodSiteOscillationTime_pos hu j
  have hRatio := goodSiteGaussianRatio_eq hu j
  have hEq :
      ((goodSiteOscillationCutoff u j / 8) / Real.sqrt (4 * goodSiteOscillationTime u j) / 36) ^ 2 =
      (((goodSiteOscillationCutoff u j / 2) / Real.sqrt (2 * goodSiteOscillationTime u j)) / 36) ^ 2 / 32 := by
    simp only [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * goodSiteOscillationTime u j),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * goodSiteOscillationTime u j)]
    ring
  unfold coldBridgeIrregularNoiseBound
  rw [hEq, hRatio]
  congr 4
  ring

set_option maxHeartbeats 1800000 in
/-- A genuine all-winding, pin-uniform bound on the cold irregularity
event at the two physical mesh scales. -/
theorem exists_bridgeEndpointKernel_goodSiteProjectedIrregular_le {t : ℝ} (ht : 0 < t) :
    ∃ (c : ℝ) (M K : ℝ≥0∞), 0 < c ∧ M ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ (L : SideLength), t ≤ L.val ^ 2 → ∀ {u : ℝ}, 0 < u →
        (∀ j, 2 * goodSiteOscillationTime u j ≤ t) → ∀ e : LabelledEndpoints ⟨1, L⟩,
          bridgeEndpointKernel ⟨1, L⟩ (t + t)
            ((goodSiteProjectedIrregular L (t + t) u).indicator (fun _ ↦ 1)) e ≤
              2 * (K * (coldBridgeIrregularNoiseBound t u c M false + coldBridgeIrregularNoiseBound t u c M true)) := by
  obtain ⟨c, M, hc, hM, hWiener⟩ := wiener_norm_gaussian_tail
  obtain ⟨D, hD, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let K := ENNReal.ofReal (D / (Real.sqrt t) ^ 3)
  refine ⟨c, M, K, hc, hM.ne, ENNReal.ofReal_ne_top, ?_⟩
  intro L hL u hu hτ e
  let B (j : Bool) := coldArcProjectedOscillation L (t + t) (2 * goodSiteOscillationTime u j)
    (goodSiteOscillationCutoff u j / 2)
  let f (j : Bool) : ConfigurationPath 1 L → ℝ≥0∞ := (B j).indicator 1
  have hf (j : Bool) : Measurable (f j) := measurable_const.indicator
    (isOpen_coldArcProjectedOscillation L _ _ _).measurableSet
  have hHeat' (x y : Torus L) : freeTorusHeatKernel L t x y ≤ K := by
    refine (hHeat L ht hL x y).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_of_le_one_right (div_nonneg hD (by positivity))
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hPoint (ω : ConfigurationPath 1 L) :
      (goodSiteProjectedIrregular L (t + t) u).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ f false ω + f true ω := by
    by_cases h : ω ∈ goodSiteProjectedIrregular L (t + t) u
    · rw [indicator_of_mem h]
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have hτ' : goodSiteOscillationTime u j ≤ t + t := by linarith only [hτ j, ht]
      have hB : ω ∈ B j := singletonMeshOscillation_subset_coldArcProjectedOscillation (add_pos ht ht)
        (goodSiteOscillationTime_pos hu j) hτ' (div_nonneg (goodSiteOscillationCutoff_nonneg hu j) (by norm_num)) hj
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
  exact add_le_add (hEach false) (hEach true)

end
end BoseEinstein
