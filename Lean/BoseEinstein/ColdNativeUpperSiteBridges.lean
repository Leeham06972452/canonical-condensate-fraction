import BoseEinstein.ColdNativeUpperSiteTails
import BoseEinstein.CanonicalColdIrregularBridgeLimit

/-! # Fixed-duration comparison for rounded cold upper site tests -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff OAI.HardSphere.FreeVisits
open scoped Classical ENNReal Topology

open private singletonMeshOscillation_subset_coldArcProjectedOscillation from BoseEinstein.CanonicalColdIrregularBridgeTail
open private coldArcProjectedOscillation_subset_singletonMesh from BoseEinstein.CanonicalColdIrregularBridgeTail
open private goodSiteOscillationTime_pos goodSiteOscillationCutoff_nonneg goodSiteMesh_pos_and_step from BoseEinstein.CanonicalMarkedIrregularMesh
open private singletonMeshOscillation_freeTrajectory_iff from BoseEinstein.SingletonMeshOscillation
open private bridgeEndpointKernel_add_weight from BoseEinstein.CanonicalColdMeshBridgeMoment
open private exists_freeTorusHeatKernel_rpow_half_le_broadened from BoseEinstein.CanonicalColdLocalizedBridgeMoment
open private bridgeEndpointKernel_scaledExpSub_le_event_cauchy coldLocalizedHeatTest_exp_rpow_half_le from BoseEinstein.CanonicalColdWeightedIrregularMajorant

noncomputable section

/-- Clock converting the short physical duration into the time of a longer arc. -/
def coldNativePrefixClock {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : Time :=
  ⟨s / t, div_nonneg hs.le (hs.le.trans hst), (div_le_one (hs.trans_le hst)).mpr hst⟩

private theorem coldNativePrefixClock_time {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (u : Time) :
    t * (prefixTime (coldNativePrefixClock hs hst) u : ℝ) = s * (u : ℝ) := by
  change t * (s / t * (u : ℝ)) = _
  rw [← mul_assoc, mul_comm t (s / t), div_mul_cancel₀ _ (hs.trans_le hst).ne']

private theorem prefix_canonicalMarkedColdArm (b : Box) (T : Temperature) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (htβ : t < T.val⁻¹ / 2)
    (p : CanonicalLoopSample b × (Fin b.particles → Bool)) :
    configurationPrefix b.particles b.side (coldNativePrefixClock hs hst)
      (canonicalMarkedColdArm b T t (hs.trans_le hst) htβ false p) =
      canonicalMarkedColdArm b T s hs (hst.trans_lt htβ) false p := by
  apply ContinuousMap.ext
  intro u
  change canonicalLoopHalfPath b T false p.1
    (prefixTime (canonicalColdArmClock T t (hs.trans_le hst) htβ) (prefixTime (coldNativePrefixClock hs hst) u)) =
    canonicalLoopHalfPath b T false p.1 (prefixTime (canonicalColdArmClock T s hs (hst.trans_lt htβ)) u)
  congr 1
  apply Subtype.ext
  have hT : 0 < T.val⁻¹ / 2 := (hs.trans_le hst).trans htβ
  apply (mul_left_cancel₀ hT.ne')
  change (T.val⁻¹ / 2) * ((canonicalColdArmClock T t (hs.trans_le hst) htβ : ℝ) *
      (prefixTime (coldNativePrefixClock hs hst) u : ℝ)) =
    (T.val⁻¹ / 2) * ((canonicalColdArmClock T s hs (hst.trans_lt htβ) : ℝ) * (u : ℝ))
  rw [← mul_assoc, ← mul_assoc, canonicalColdArmClock_physicalTime, canonicalColdArmClock_physicalTime,
    coldNativePrefixClock_time]

/-- The incidence score only increases after extending the same short arc
provided that each selected short path still satisfies the longer test. -/
theorem coldNativeUpperSiteScoreMoment_le_of_longer (b : Box) (v : Interaction) (T : Temperature)
    {s t R η : ℝ} (hs : 0 < s) (hst : s ≤ t) (htβ : t < T.val⁻¹ / 2) (hη : 0 ≤ η)
    {m : ℕ} (S : Finset (Child m)) {E E' : Set (ConfigurationPath 1 b.side)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hExtend : ∀ ω, configurationPrefix 1 b.side (coldNativePrefixClock hs hst) ω ∈ E → ω ∈ E') :
    coldNativeUpperSiteScoreMoment b v T s R S η E ≤ coldNativeUpperSiteScoreMoment b v T t R S η E' := by
  let F := coldNativeUpperSiteScore b S R η E
  let F' := coldNativeUpperSiteScore b S R η E'
  let α : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let u := coldNativePrefixClock hs hst
  have hF : Measurable F := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
    coldNativeSiteOverlap η hE
  have hF' : Measurable F' := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
    coldNativeSiteOverlap η hE'
  unfold coldNativeUpperSiteScoreMoment
  rw [lintegral_canonicalSubperiodArcDensity_eq_marked b v T α s hs (hst.trans_lt htβ)
    (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal,
    lintegral_canonicalSubperiodArcDensity_eq_marked b v T α t (hs.trans_le hst) htβ
    (measurable_canonicalColdArcTotalScore b hF').exp.ennreal_ofReal]
  refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  unfold canonicalColdArcTotalScore
  apply Finset.sum_le_sum
  intro i _
  rw [← prefix_canonicalMarkedColdArm b T hs hst htβ p]
  let ω := MarkedSegment.singleSegment (canonicalMarkedColdArm b T t (hs.trans_le hst) htβ false p) i
  let P := configurationPrefix 1 b.side u
  change F (P ω) ≤ F' ω
  by_cases h : P ω ∈ E
  · have h' : ω ∈ E' := hExtend ω h
    have hSub : canonicalPathVisitedSites S (torusMeshCenter b.side) (200 * R) (P ω) ⊆
        canonicalPathVisitedSites S (torusMeshCenter b.side) (200 * R) ω := by
      intro j hj
      obtain ⟨hjS, q, hq⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjS, prefixTime u q, hq⟩
    have hCount : ((canonicalPathVisitedSites S (torusMeshCenter b.side) (200 * R) (P ω)).card : ℝ) ≤
        (canonicalPathVisitedSites S (torusMeshCenter b.side) (200 * R) ω).card := by
      exact_mod_cast Finset.card_le_card hSub
    simp only [F, F', coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_mem h, indicator_of_mem h']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCount hη) (by positivity)
  · rw [show F (P ω) = 0 by simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_notMem h]]
    exact testedMeshVisitorWeight_nonneg S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap hη E' ω

/-- Any projected irregularity on a shorter arm leaves a pair of nearby
physical times with a large displacement on the longer trajectory. -/
def coldNativeExtendedIrregular (L : SideLength) (t u : ℝ) : Set (ConfigurationPath 1 L) :=
  ⋃ j : Bool, coldArcProjectedOscillation L t (2 * goodSiteOscillationTime u j)
    (goodSiteOscillationCutoff u j / 2)

theorem isOpen_coldNativeExtendedIrregular (L : SideLength) (t u : ℝ) :
    IsOpen (coldNativeExtendedIrregular L t u) :=
  isOpen_iUnion fun j ↦ isOpen_coldArcProjectedOscillation L t (2 * goodSiteOscillationTime u j)
    (goodSiteOscillationCutoff u j / 2)

theorem coldNativeExtendedIrregular_of_prefix (L : SideLength) {s t u : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hu : 0 < u) (hTime : ∀ j, goodSiteOscillationTime u j ≤ s)
    (ω : ConfigurationPath 1 L)
    (hω : configurationPrefix 1 L (coldNativePrefixClock hs hst) ω ∈ goodSiteProjectedIrregular L s u) :
    ω ∈ coldNativeExtendedIrregular L t u := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hω
  obtain ⟨a, b, hTime', hDist⟩ := singletonMeshOscillation_subset_coldArcProjectedOscillation hs
    (goodSiteOscillationTime_pos hu j) (hTime j) (div_nonneg (goodSiteOscillationCutoff_nonneg hu j) (by norm_num)) hj
  let clock := coldNativePrefixClock hs hst
  refine mem_iUnion.mpr ⟨j, prefixTime clock a, prefixTime clock b, ?_, hDist⟩
  rw [← abs_of_nonneg (hs.trans_le hst).le, ← abs_mul, mul_sub,
    coldNativePrefixClock_time, coldNativePrefixClock_time, ← mul_sub, abs_mul, abs_of_pos hs]
  exact hTime'

/-- One fixed-duration exceptional moment works for every shorter native arm
whose physical oscillation scales fit inside the arm. -/
theorem coldNativeUpperIrregularScoreMoment_le_of_longer (b : Box) (v : Interaction) (T : Temperature)
    {s t R η u : ℝ} (hs : 0 < s) (hst : s ≤ t) (htβ : t < T.val⁻¹ / 2) (hη : 0 ≤ η)
    (hu : 0 < u) (hTime : ∀ j, goodSiteOscillationTime u j ≤ s) {m : ℕ} (S : Finset (Child m)) :
    coldNativeUpperSiteScoreMoment b v T s R S η (goodSiteProjectedIrregular b.side s u) ≤
      coldNativeUpperSiteScoreMoment b v T t R S η (coldNativeExtendedIrregular b.side t u) :=
  coldNativeUpperSiteScoreMoment_le_of_longer b v T hs hst htβ hη S
    (measurableSet_goodSiteProjectedIrregular b.side s u)
    (isOpen_coldNativeExtendedIrregular b.side t u).measurableSet
    (coldNativeExtendedIrregular_of_prefix b.side hs hst hu hTime)

/-- The longer-arm exceptional event has the same pinned Gaussian bound as
the mesh projection on that arm, with the two physical regularity scales. -/
theorem exists_bridgeEndpointKernel_coldNativeExtendedIrregular_le {t : ℝ} (ht : 0 < t) :
    ∃ (c : ℝ) (M K : ℝ≥0∞), 0 < c ∧ M ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ (L : SideLength), t ≤ L.val ^ 2 → ∀ {u : ℝ}, 0 < u →
        (∀ j, 2 * goodSiteOscillationTime u j ≤ t) → ∀ e : LabelledEndpoints ⟨1, L⟩,
          bridgeEndpointKernel ⟨1, L⟩ (t + t)
            ((coldNativeExtendedIrregular L (t + t) u).indicator (fun _ ↦ 1)) e ≤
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
  exact add_le_add (hEach false) (hEach true)

/-- At a fixed upper duration the extended irregularity weight has a
localized heat majorant with a charge tending to zero. -/
theorem exists_bridgeEndpointKernel_coldNativeExtendedIrregularScore_le_coverHeat
    {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ∃ (c : ℝ) (charge : ℝ → ℝ≥0∞), 0 < c ∧ (∀ u, charge u ≠ ∞) ∧
      Tendsto (fun u ↦ (charge u).toReal) (𝓝[>] 0) (𝓝 0) ∧
      ∀ (b : Box), 8 * (t + t) ≤ b.side.val ^ 2 → ∀ {m : ℕ}, 0 < m →
        1 ≤ torusMeshWidth b.side m → ∀ (S : Finset (Child m)) [Nonempty S],
        ∀ {u : ℝ}, 0 < u → (∀ j, 2 * goodSiteOscillationTime u j ≤ t) →
        ∀ e : LabelledEndpoints (b.withParticles 1),
          let R := torusMeshWidth b.side m
          let ψ := fun x ↦ Real.exp (-c * coldCoverDistance b.side (201 * R)
            (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (t + t))
          bridgeEndpointKernel (b.withParticles 1) (t + t)
            (fun ω ↦ ENNReal.ofReal (Real.exp (coldNativeUpperSiteScore b S R η
              (coldNativeExtendedIrregular b.side (t + t) u) ω) - 1)) e ≤
              charge u * coldSingletonLocalizedHeatTest b (16 * (t + t)) ψ e := by
  obtain ⟨c, B, hc, hB, hSpatial⟩ := exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_localizedHeat ht hη
  obtain ⟨c₀, M, K, hc₀, hM, hK, hRare⟩ := exists_bridgeEndpointKernel_coldNativeExtendedIrregular_le ht
  obtain ⟨D, hD, hMoment⟩ := exists_uniform_bridgeEndpointKernel_meshVisitorExp_le ht
    (show 0 ≤ 4 * η by positivity)
  obtain ⟨H, hH, hHeat⟩ := exists_freeTorusHeatKernel_rpow_half_le_broadened
    (show 0 < 8 * (t + t) by positivity)
  let C := B ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) * H
  let Q (u : ℝ) := (2 * (K * (coldBridgeIrregularNoiseBound t u c₀ M false +
    coldBridgeIrregularNoiseBound t u c₀ M true))) ^ (1 / 4 : ℝ)
  let charge (u : ℝ) := C * Q u
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)) hH
  have hQ (u : ℝ) : Q u ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hK (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)) <;>
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top)
  have hLimit : Tendsto (fun u ↦ (charge u).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [charge, ENNReal.toReal_mul, mul_zero] using
      (tendsto_coldBridgeIrregularFactor_toReal_zero ht hc₀ (K := K) hM).const_mul C.toReal
  refine ⟨c / 2, charge, by positivity, fun u ↦ ENNReal.mul_ne_top hC (hQ u), hLimit, ?_⟩
  intro b hSide m hm hWidth S hS u hu hTime e R ψ
  let s := t + t
  let center := torusMeshCenter b.side (m := m)
  let d := coldCoverDistance b.side (201 * R) (fun i : S ↦ center i.val)
  let A := coldCoverRegion b.side (201 * R) (fun i : S ↦ center i.val)
  let E := coldNativeExtendedIrregular b.side s u
  let F := coldNativeUpperSiteScore b S R η E
  let w (ω : ConfigurationPath 1 b.side) := ENNReal.ofReal (Real.exp (F ω) - 1)
  let U := coldSingletonLocalizedHeatTest b (4 * s) (fun x ↦ Real.exp (-c * d x ^ 2 / s))
  let P := 2 * (K * (coldBridgeIrregularNoiseBound t u c₀ M false + coldBridgeIrregularNoiseBound t u c₀ M true))
  let μ := bridgeEndpointKernel (b.withParticles 1) s w e
  have hs : 0 < s := add_pos ht ht
  have hSide' : 2 * s ≤ b.side.val ^ 2 := (show 2 * s ≤ 8 * s by linarith).trans hSide
  have hSide'' : t ≤ b.side.val ^ 2 := (show t ≤ 2 * s by dsimp only [s]; linarith).trans hSide'
  obtain ⟨hHome, hGeom⟩ := coldNativeSiteOverlap_geometry b.side hm hWidth
  have hA : IsOpen A := isOpen_coldCoverRegion b.side (201 * R) (fun i : S ↦ center i.val)
  have hCover (i : Child m) (hi : i ∈ S) (x : Torus b.side)
      (hx : torusDistance b.side (center i) x ≤ 200 * R) : x ∈ A :=
    ⟨⟨i, hi⟩, hx.trans_lt (by linarith only [show 1 ≤ R from hWidth])⟩
  have hE : MeasurableSet E := (isOpen_coldNativeExtendedIrregular b.side s u).measurableSet
  have hF : Measurable F := measurable_testedMeshVisitorWeight S center (200 * R) coldNativeSiteOverlap η hE
  have hF₀ := testedMeshVisitorWeight_nonneg S center (200 * R) coldNativeSiteOverlap hη E
  have hOff (ω : ConfigurationPath 1 b.side) (hω : ω ∉ E) : F ω = 0 := by
    simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_notMem hω]
  have h₁ : μ ≤ B * U e := by
    have h := hSpatial b hSide' hm S center (fun i _ ↦ hHome i) coldNativeSiteOverlap hGeom
      hE hA hCover d (coldCoverDistance_nonneg _ _ _) (coldCoverDistance_le_torusDistance _ _ _)
      zero_le_one le_rfl e
    simpa only [μ, w, F, U, s, R, coldNativeUpperSiteScore, center, one_mul, ENNReal.ofReal_one] using h
  have hFD : bridgeEndpointKernel (b.withParticles 1) s
      (fun ω ↦ ENNReal.ofReal (Real.exp (4 * F ω))) e ≤ D := by
    have hScale (ω : ConfigurationPath 1 b.side) : 4 * F ω =
        testedMeshVisitorWeight S center (200 * R) coldNativeSiteOverlap (4 * η) E ω := by
      by_cases hω : ω ∈ E
      · simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_mem hω]
        ring
      · simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_notMem hω, mul_zero]
    simp_rw [hScale]
    exact hMoment b.side hm hSide'' S center (fun i _ ↦ hHome i) coldNativeSiteOverlap hGeom E e
  have h₂ : μ ≤ D ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) := by
    have h := bridgeEndpointKernel_scaledExpSub_le_event_cauchy b hs hE hF hF₀ hOff zero_le_one le_rfl e
    simp only [one_mul, ENNReal.ofReal_one] at h
    exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hFD (by norm_num))
      (ENNReal.rpow_le_rpow (hRare b.side hSide'' hu hTime e) (by norm_num)))
  have hμ : μ = μ ^ (1 / 2 : ℝ) * μ ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  refine hμ.le.trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow h₁ (by norm_num)) (ENNReal.rpow_le_rpow h₂ (by norm_num))).trans ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hBoth (v : ℝ≥0∞) : (v ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = v ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
  simp only [hBoth]
  have hU := coldLocalizedHeatTest_exp_rpow_half_le b (c := c) hs d e H (hHeat b.side hSide (e.1 0) (e.2 0))
  exact (mul_le_mul' (mul_le_mul' le_rfl hU) le_rfl).trans_eq
    (by dsimp only [charge, C, Q, P, s, ψ, d, center]; ac_rfl)

/-- The native visitor score uses a charge linear in any chosen small tilt. -/
theorem exists_bridgeEndpointKernel_coldNativeVisitorScore_le_coverHeat {t : ℝ} (ht : 0 < t) :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C ≠ ∞ ∧
      ∀ (b : Box), 2 * (t + t) ≤ b.side.val ^ 2 → ∀ {m : ℕ}, 0 < m →
        1 ≤ torusMeshWidth b.side m → ∀ (S : Finset (Child m)) [Nonempty S],
        ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 → ∀ e : LabelledEndpoints (b.withParticles 1),
          let R := torusMeshWidth b.side m
          let ψ := fun x ↦ Real.exp (-c * coldCoverDistance b.side (201 * R)
            (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (t + t))
          bridgeEndpointKernel (b.withParticles 1) (t + t)
            (fun ω ↦ ENNReal.ofReal (Real.exp (coldNativeUpperSiteScore b S R η univ ω) - 1)) e ≤
              (ENNReal.ofReal η * C) * coldSingletonLocalizedHeatTest b (4 * (t + t)) ψ e := by
  obtain ⟨c, C, hc, hC, hBridge⟩ := exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_localizedHeat ht
    (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨c, C, hc, hC, ?_⟩
  intro b hSide m hm hWidth S hS η hη hη₁ e R ψ
  let center := torusMeshCenter b.side (m := m)
  let d := coldCoverDistance b.side (201 * R) (fun i : S ↦ center i.val)
  let A := coldCoverRegion b.side (201 * R) (fun i : S ↦ center i.val)
  obtain ⟨hHome, hGeom⟩ := coldNativeSiteOverlap_geometry b.side hm hWidth
  have hA : IsOpen A := isOpen_coldCoverRegion b.side (201 * R) (fun i : S ↦ center i.val)
  have hCover (i : Child m) (hi : i ∈ S) (x : Torus b.side)
      (hx : torusDistance b.side (center i) x ≤ 200 * R) : x ∈ A :=
    ⟨⟨i, hi⟩, hx.trans_lt (by linarith only [show 1 ≤ R from hWidth])⟩
  have hScale (ω : ConfigurationPath 1 b.side) : coldNativeUpperSiteScore b S R η univ ω =
      η * testedMeshVisitorWeight S center (200 * R) coldNativeSiteOverlap 1 univ ω := by
    simp only [coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_univ, one_mul]
    ring
  simp_rw [hScale]
  exact hBridge b hSide hm S center (fun i _ ↦ hHome i) coldNativeSiteOverlap hGeom MeasurableSet.univ
    hA hCover d (coldCoverDistance_nonneg _ _ _) (coldCoverDistance_le_torusDistance _ _ _) hη hη₁ e

end
end BoseEinstein
