import BoseEinstein.CanonicalSubperiodTerminalIntensityBounds
import BoseEinstein.CanonicalColdDiameterAffine
import BoseEinstein.CanonicalColdSingletonAffineHeat
import BoseEinstein.CanonicalMarkedColdPartitionInterpolation
import BoseEinstein.CanonicalColdTrimmedCut
import BoseEinstein.CanonicalMarkedColdCoverProfile
import BoseEinstein.DeletionTransportTerminalCubeLifts

/-! The terminal diameter cost through the actual degree-one cold arc law. -/
namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

open private subperiodDiameterEvent from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private integral_bounded_on_liftedBranch from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private lintegral_coldRemovedArcKernel_realRankOneProduct from BoseEinstein.CanonicalMarkedColdHeatAffine
open private exists_singletonNormalHeat_measurable_bound ofReal_weighted_add_le
  from BoseEinstein.CanonicalColdSingletonAffineHeat
open private measurable_canonicalPhaseZeroPosition from BoseEinstein.CanonicalTerminalCountMean
open private map_canonicalLoopMeasure_closing_eq_cut from BoseEinstein.CanonicalSubperiodActualShortageReduction

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Label" => Fin b.particles
local notation "Path" => ConfigurationPath 1 b.side

private def coldDiameterCount (Q : Set (Torus b.side)) (D : ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b Q D) ω).card : ℝ≥0∞)

private theorem coldDiameterCount_eq_sum (Q : Set (Torus b.side)) (D : ℝ)
    (ω : ConfigurationPath b.particles b.side) :
    coldDiameterCount b Q D ω = ∑ i : Label, (coldOutwardDiameterTest b Q D).indicator
      (1 : Path → ℝ≥0∞) (MarkedSegment.singleSegment ω i) := by
  unfold coldDiameterCount canonicalHalfTestedLabels
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : MarkedSegment.singleSegment ω i ∈ coldOutwardDiameterTest b Q D <;> simp [hi]

private theorem measurable_coldDiameterCount {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (D : ℝ) : Measurable (coldDiameterCount b Q D) :=
  (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    (measurable_card_canonicalHalfTestedLabels b (measurableSet_coldOutwardDiameterTest b hQ D))

private theorem coldDiameterCount_relabel (Q : Set (Torus b.side)) (D : ℝ)
    (σ : Equiv.Perm Label) (ω : ConfigurationPath b.particles b.side) :
    coldDiameterCount b Q D (relabelPath b σ ω) = coldDiameterCount b Q D ω := by
  simp only [coldDiameterCount_eq_sum]
  have h (i : Label) : MarkedSegment.singleSegment (relabelPath b σ ω) i =
      MarkedSegment.singleSegment ω (σ i) := by
    apply ContinuousMap.ext
    intro t
    funext j
    change relabelPath b σ ω t i = ω t (σ i)
    rw [relabelPath_apply, relabelConfiguration_apply]
  simp_rw [h]
  exact Equiv.sum_comp σ (fun i ↦ (coldOutwardDiameterTest b Q D).indicator
    (1 : Path → ℝ≥0∞) (MarkedSegment.singleSegment ω i))

set_option maxHeartbeats 1800000 in
/-- A large lifted arm is detected by its outward projected short arc when
the threshold is below half a torus side. The two sides have the same
canonical marginal, and a rejected label is charged at most once per side. -/
theorem lintegral_canonicalSubperiodTerminalDiameterLossAt_le_coldDiameterCount
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {D : ℝ} (hD : 0 ≤ D) (hSide : D < b.side.val / 2)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∫⁻ p : Lift, (canonicalSubperiodTerminalDiameterLossAt b r D Q p : ℝ≥0∞)
      ∂canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr) ≤
      2 * ∫⁻ ω, ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b Q D) ω).card : ℝ≥0∞)
        ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r) := by
  let μ := canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
  let C (s : Fin 2) (p : Lift) := coldDiameterCount b Q D (canonicalSubperiodOutwardArmPath b r s p)
  let f := canonicalSubperiodTerminalDiameterLossAt b r D Q
  have hC (s : Fin 2) : Measurable (C s) := (measurable_coldDiameterCount b hQ D).comp
    (measurable_canonicalSubperiodOutwardArmPath b r s)
  have hLoss : ∀ᵐ p ∂μ, (f p : ℝ≥0∞) ≤ C 0 p + C 1 p := by
    unfold μ canonicalSubperiodLiftedMeasure
    apply Measure.ae_smul_measure
    rw [ae_finsetSum_measure_iff]
    intro τ _
    rw [ae_finsetSum_measure_iff]
    intro σ _
    let ν := canonicalSubperiodLiftedBranchMeasure b (.hardSphere a) l hr τ σ
    have hAC : ν ≪ subperiodOuterRecordLaw b l ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ) :=
      withDensity_absolutelyContinuous _ _
    let data := canonicalSubperiodFreezeData b r 0 0 0 0 0
    filter_upwards [canonicalSubperiodRecordFits_ae b hr τ σ 0 0 0 0 0 (subperiodOuterRecordLaw b l) ν hAC]
      with p hp
    have hPin (j : Label × Fin 2) : openArmPinnedSamplePath b.side r (p.2 j).2 1 0 = p.1.1.2 j.1 := by
      rw [openArmPinnedSamplePath_apply]
      change localTorusPositionProject b.side (data.armPath (canonicalSubperiodFreezeSample b p) j 1) = _
      rw [data.armPath_one hp j]
      exact hp.endpoint j.1 j.2
    have hArm (i : Label) (s : Fin 2) (q : Time) :
        MarkedSegment.singleSegment (canonicalSubperiodOutwardArmPath b r s p) i q 0 =
          openArmPinnedSamplePath b.side r (p.2 (i, s)).2 (reverseTime q) 0 := rfl
    have hTest (j : Label × Fin 2) (hj : p ∈ subperiodDiameterEvent b r D Q j) :
        MarkedSegment.singleSegment (canonicalSubperiodOutwardArmPath b r j.2 p) j.1 ∈
          coldOutwardDiameterTest b Q D := by
      have hj' : p.1.1.2 j.1 ∈ Q ∧ (p.2 j).2 ∈ openArmPinnedDiameterFail r D := hj
      obtain ⟨s, u, hWide⟩ := openArmPinnedDiameterFail_subset_projected b.side r hD hSide hj'.2
      refine ⟨?_, reverseTime s, reverseTime u, ?_⟩
      · rw [hArm, reverseTime_zero, hPin]
        exact hj'.1
      · rw [hArm, hArm, reverseTime_reverse, reverseTime_reverse]
        exact hWide
    refine (Nat.cast_le.mpr (canonicalSubperiodTerminalDiameterLossAt_le_armCount b r D Q p)).trans ?_
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [C, coldDiameterCount_eq_sum]
    let F (j : Label × Fin 2) := (coldOutwardDiameterTest b Q D).indicator (1 : Path → ℝ≥0∞)
      (MarkedSegment.singleSegment (canonicalSubperiodOutwardArmPath b r j.2 p) j.1)
    have hSum : (∑ j : Label × Fin 2, F j) = (∑ i : Label, F (i, 0)) + ∑ i : Label, F (i, 1) := by
      rw [← Equiv.sum_comp (Equiv.prodComm (Fin 2) Label), Fintype.sum_prod_type, Fin.sum_univ_two]
      rfl
    change _ ≤ (∑ i : Label, F (i, 0)) + ∑ i : Label, F (i, 1)
    rw [← hSum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : p ∈ subperiodDiameterEvent b r D Q j
    · simp [hj, F, hTest j hj]
    · simp [hj]
  calc
    _ ≤ ∫⁻ p, C 0 p + C 1 p ∂μ := lintegral_mono_ae hLoss
    _ = _ := by
      rw [lintegral_add_left (hC 0),
        lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_coldArcDensity b a T hl hr ht 0
          (measurable_coldDiameterCount b hQ D) (coldDiameterCount_relabel b Q D),
        lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_coldArcDensity b a T hl hr ht 1
          (measurable_coldDiameterCount b hQ D) (coldDiameterCount_relabel b Q D), two_mul]
      rfl

private theorem lintegral_coldDiameterCount_eq_markedSingleton
    (α : Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (D : ℝ) :
    (∫⁻ ω, coldDiameterCount b Q D ω
        ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) =
      ∫⁻ p, ∑ J ∈ (Finset.univ : Finset Label).powersetCard 1,
        ∏ i ∈ J, (coldOutwardDiameterTest b Q D).indicator (1 : Path → ℝ≥0∞)
          (MarkedSegment.singleSegment (canonicalMarkedColdArm b T r hr hShort false p) i)
        ∂canonicalMarkedLoopMeasure b (.hardSphere a) T α := by
  rw [lintegral_canonicalColdArcDensity_eq_marked b a T α r hr hShort (measurable_coldDiameterCount b hQ D)]
  apply lintegral_congr
  intro p
  rw [coldDiameterCount_eq_sum, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]

set_option maxHeartbeats 2600000 in
/-- Partition-normalized strip interpolation for the actual marked
singleton bridge. The partition ratio is raised to the short time fraction,
and the cut moments use the probability laws of their own sectors. -/
theorem lintegral_canonicalMarkedColdUnorderedWeight_singleton_le_partitionNormalizedCuts
    (m : ℕ) (α : Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : Path → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let θ := s / T.val⁻¹
    let Z_A := interactionPartitionFunction A (.hardSphere a) T
    let Z_B := interactionPartitionFunction B (.hardSphere a) T
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard 1,
      ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤ q * ENNReal.ofReal ((Z_A / Z_B) ^ θ) *
      (ENNReal.ofReal (1 - θ) *
        (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw B (.hardSphere a) T) +
      ENNReal.ofReal θ * (freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
        ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw A (.hardSphere a) T)) := by
  intro A B θ Z_A Z_B
  let X := LabelledEndpoints (b.withParticles 1)
  let Y := Configuration (b.withParticles 1)
  let μ := EndpointVolume (b.withParticles 1)
  let K := canonicalColdRemovedArcKernel b m 1 a s (T.val⁻¹ - s)
  let F (z x : Torus b.side) := coldLocalizedHeatFeature b.side h ψ x z
  let Fc (z x : Torus b.side) := (F z x : ℂ)
  have hF : Measurable (Function.uncurry F) := (measurable_coldHeatFeature b.side h hψ).comp
    (measurable_snd.prodMk measurable_fst)
  have hFz (z) : Measurable (F z) := hF.comp (measurable_const.prodMk measurable_id)
  have hFcz (z) : Measurable (Fc z) := Complex.continuous_ofReal.measurable.comp (hFz z)
  have hF₀ (z x) : 0 ≤ F z x := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨M, hM, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hFB (z x) : F z x ≤ M.toReal := by
    dsimp only [F, coldLocalizedHeatFeature]
    apply (mul_le_of_le_one_left ENNReal.toReal_nonneg ?_).trans (ENNReal.toReal_mono hM (hHeat x z))
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
  have hFcB (z x) : ‖Fc z x‖ ≤ M.toReal := by
    change ‖(F z x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hF₀ z x)]
    exact hFB z x
  have hLp (z : Torus b.side) : MemLp (Fc z) 2 volume :=
    MemLp.of_bound (hFcz z).aestronglyMeasurable M.toReal (Filter.Eventually.of_forall (hFcB z))
  let g (z : Torus b.side) := (hLp z).toLp (Fc z)
  have hg (z : Torus b.side) : g z =ᵐ[volume] Fc z := (hLp z).coeFn_toLp
  obtain ⟨N, hNm, hNb, hNe⟩ := exists_singletonNormalHeat_measurable_bound b m a T hZB hh hψ hψB g hg
  obtain ⟨H, hHm, hHb, hHe⟩ :=
    exists_coldSmearedProductAntiNormalMoment_singleton_measurable_bound b m a T hZA hZB hh hψ hψ₀ hψB g hg
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hsβ : s < T.val⁻¹ := hShort.trans (half_lt_self hβ)
  have hθ : 0 ≤ θ := div_nonneg hs.le hβ.le
  have hθ₁ : θ ≤ 1 := (div_le_one₀ hβ).mpr hsβ.le
  let zRatio := Z_A / Z_B
  have hzRatio : 0 < zRatio := div_pos hZA hZB
  let qRatio := ENNReal.ofReal zRatio
  have hqRatio₀ : qRatio ≠ 0 := (ENNReal.ofReal_pos.mpr hzRatio).ne'
  have hqRatioInf : qRatio ≠ ∞ := ENNReal.ofReal_ne_top
  have hqRatio : qRatio = (ENNReal.ofReal Z_B)⁻¹ * ENNReal.ofReal Z_A := by
    change ENNReal.ofReal (Z_A / Z_B) = _
    rw [ENNReal.ofReal_div_of_pos hZB, div_eq_mul_inv, mul_comm]
  have hqInv : ENNReal.ofReal zRatio⁻¹ = qRatio⁻¹ :=
    ENNReal.ofReal_inv_of_pos hzRatio
  let V (p : Y × X) := K p.2 * ENNReal.ofReal (F (p.1 0) (p.2.1 0) * F (p.1 0) (p.2.2 0))
  have hVL : Measurable (fun p : Y × X ↦ (p.1 0, p.2.1 0)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd.fst)
  have hVR : Measurable (fun p : Y × X ↦ (p.1 0, p.2.2 0)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)
  have hV : Measurable V := ((measurable_canonicalColdRemovedArcKernel b m 1 a s _).comp measurable_snd).mul
    ((hF.comp hVL).mul (hF.comp hVR)).ennreal_ofReal
  let n := ((m + 1).descFactorial 1 : ℝ≥0∞)
  let zB := (ENNReal.ofReal Z_B)⁻¹
  let phase := ENNReal.ofReal (zRatio ^ θ)
  have hSection (z : Y) : (n * zB) * (∫⁻ p, V (z, p) ∂μ) ≤ phase *
      (ENNReal.ofReal (1 - θ) * N z + ENNReal.ofReal θ * (qRatio⁻¹ * H (z 0))) := by
    let L := (coldRemovedArcSmearedProductIntegral b m 1 a s (T.val⁻¹ - s) (fun i ↦ Fc (z i))).re
    have hL : (∫⁻ p, V (z, p) ∂μ) = ENNReal.ofReal L := by
      simpa only [V, Fin.prod_univ_one, L, K] using
        lintegral_coldRemovedArcKernel_realRankOneProduct b m 1 a hs (sub_pos.mpr hsβ)
          (fun i ↦ hFz (z i)) (fun i ↦ hF₀ (z i)) ENNReal.toReal_nonneg (fun i ↦ hFB (z i))
    rw [hL, show (n * zB) * ENNReal.ofReal L = ENNReal.ofReal (((m + 1).descFactorial 1 : ℝ) * L / Z_B) by
      rw [ENNReal.ofReal_div_of_pos hZB, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      dsimp only [n, zB]
      rw [div_eq_mul_inv]
      ac_rfl]
    let G (i : Fin 1) := g (z i)
    let normal := coldSmearedProductNormalMoment b m 1 a T G
    let anti := coldSmearedProductAntiNormalMoment b m 1 a T G
    have hStrip : ((m + 1).descFactorial 1 : ℝ) * L / Z_B ≤
        zRatio ^ θ * ((1 - θ) * normal + θ * (zRatio⁻¹ * anti)) := by
      have hS := coldRemovedArcSmearedProductIntegral_le_partition_interpolation b m 1 a T hs hsβ G
        (fun i ↦ Fc (z i)) (fun i ↦ hFcz (z i)) ENNReal.toReal_nonneg (fun i ↦ hFcB (z i))
        (fun i ↦ hg (z i)) hZA hZB
      dsimp only at hS
      refine hS.trans_eq ?_
      congr 1
      congr 1
      congr 1
      unfold anti coldSmearedProductAntiNormalMoment
      change _ / Z_A = (Z_A / Z_B)⁻¹ * (_ / Z_B)
      field_simp [show Z_A ≠ 0 from hZA.ne', show Z_B ≠ 0 from hZB.ne']
    have hAnti : ENNReal.ofReal anti ≤ H (z 0) := by
      have hG : G = (fun _ ↦ g (z 0)) := funext fun i ↦ congrArg (fun j ↦ g (z j)) (Subsingleton.elim i 0)
      simpa only [anti, hG] using hHb (z 0)
    refine (ENNReal.ofReal_le_ofReal hStrip).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hzRatio.le _)]
    apply mul_le_mul' le_rfl
    refine ofReal_weighted_add_le hθ hθ₁ (hNb z) ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hzRatio.le), hqInv]
    exact mul_le_mul' le_rfl hAnti
  refine (lintegral_canonicalMarkedColdUnorderedWeight_le_localizedHeatFeature b m 1 a T α s hs hShort
    hw q hh hψ hU).trans ?_
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul, Fin.prod_univ_one]
  have hIntV : Measurable (fun z : Y ↦ ∫⁻ p, V (z, p) ∂μ) := hV.lintegral_prod_right'
  have hEval := measurePreserving_singletonConfiguration_apply b
  have hHmz : Measurable (fun z : Y ↦ H (z 0)) := hHm.comp hEval.measurable
  change (q * (n * zB)) * (∫⁻ z, ∫⁻ p, V (z, p) ∂μ) ≤ _
  rw [mul_assoc, ← lintegral_const_mul _ hIntV]
  refine (mul_le_mul' le_rfl (lintegral_mono hSection)).trans_eq ?_
  have hSum : Measurable (fun z : Y ↦ ENNReal.ofReal (1 - θ) * N z +
      ENNReal.ofReal θ * (qRatio⁻¹ * H (z 0))) :=
    (hNm.const_mul _).add ((hHmz.const_mul _).const_mul _)
  rw [lintegral_const_mul phase hSum,
    lintegral_add_left (hNm.const_mul _), lintegral_const_mul _ hNm,
    lintegral_const_mul _ (hHmz.const_mul _), lintegral_const_mul _ hHmz,
    hEval.lintegral_comp hHm, hNe, hHe, ← hqRatio, ← mul_assoc qRatio⁻¹,
    ENNReal.inv_mul_cancel hqRatio₀ hqRatioInf, one_mul, mul_assoc]

private theorem lintegral_canonicalCutLaw_cutFieldSum_eq_density (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫⁻ X, ENNReal.ofReal (cutFieldSum b f X) ∂canonicalCutLaw b v T) =
      ENNReal.ofReal ((b.particles : ℝ) / b.side.val ^ 3) * ∫⁻ x, ENNReal.ofReal (f x) := by
  let μ := canonicalLoopMeasure b v T
  let ν : Measure (Torus b.side) := volume
  let d := (b.side.val ^ 3)⁻¹
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hd : 0 ≤ d := inv_nonneg.mpr (pow_nonneg b.side.property.le _)
  have hMap (i : Fin b.particles) : μ.map (canonicalPhaseZeroPosition b i) = ENNReal.ofReal d • ν := by
    ext A hA
    rw [Measure.map_apply (measurable_canonicalPhaseZeroPosition b i) hA,
      Measure.smul_apply, smul_eq_mul]
    have h := canonicalPhaseZeroPosition_restrict_real b v T hZ i univ hA
    simp only [preimage_univ, inter_univ, probReal_univ, mul_one] at h
    change μ.real _ = ν.real A / b.side.val ^ 3 at h
    apply congrArg ENNReal.ofReal at h
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      div_eq_inv_mul, ← show d = (b.side.val ^ 3)⁻¹ from rfl,
      ENNReal.ofReal_mul hd, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  let g (i : Fin b.particles) (X : Configuration b) := ENNReal.ofReal (f (X i))
  have hg (i : Fin b.particles) : Measurable (g i) := hf.ennreal_ofReal.comp (measurable_pi_apply i)
  have hInt (i : Fin b.particles) : (∫⁻ X, g i X ∂canonicalCutLaw b v T) =
      ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (f x) := by
    rw [← map_canonicalLoopMeasure_closing_eq_cut b v T, lintegral_map (hg i) measurable_snd.fst.snd]
    change (∫⁻ p, ENNReal.ofReal (f (canonicalPhaseZeroPosition b i p)) ∂μ) = _
    rw [← lintegral_map hf.ennreal_ofReal (measurable_canonicalPhaseZeroPosition b i),
      hMap, lintegral_smul_measure, smul_eq_mul]
  have hSum (X : Configuration b) : ENNReal.ofReal (cutFieldSum b f X) = ∑ i, g i X := by
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hf₀ (X i))
  simp_rw [hSum]
  rw [lintegral_finsetSum _ (fun i _ ↦ hg i)]
  simp only [hInt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]

private theorem coldOrderedPositionWeight_singleton_eq_cutFieldSum (b : Box)
    (f : Torus b.side → ℝ) (X : Configuration b) :
    coldOrderedPositionWeight b 1 f X = cutFieldSum b f X := by
  let e : (Fin 1 ↪ Fin b.particles) ≃ Fin b.particles := Equiv.uniqueEmbeddingEquivResult
  change (∑ j : Fin 1 ↪ Fin b.particles, ∏ i, f (X (j i))) = ∑ i, f (X i)
  simp only [Fin.prod_univ_one]
  exact Equiv.sum_comp e (fun i ↦ f (X i))

set_option maxHeartbeats 1400000 in
/-- The mean loss in the terminal cube is bounded by twice the
single-side mean, divided by the same physical cube's volume. -/
theorem canonicalSubperiodTerminalTrimmedDiameterCost_le_of_coldDiameterBudget
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {R w : ℝ} (hD : 0 ≤ subperiodTerminalTrimDiameter R w)
    (hSide : subperiodTerminalTrimDiameter R w < b.side.val / 2)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (hVol : 0 < (volume : Measure (Torus b.side)).real Q)
    {budget : ℝ} (hBudget : 0 ≤ budget)
    (hCount : (∫⁻ ω, ((canonicalHalfTestedLabels b
      (coldOutwardDiameterTest b Q (subperiodTerminalTrimDiameter R w)) ω).card : ℝ≥0∞)
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
      ENNReal.ofReal ((volume : Measure (Torus b.side)).real Q * budget)) :
    canonicalSubperiodTerminalTrimmedDiameterCost b (.hardSphere a) T l hr R w Q ≤ 2 * budget := by
  let f := canonicalSubperiodTerminalDiameterLossAt b r (subperiodTerminalTrimDiameter R w) Q
  let V := (volume : Measure (Torus b.side)).real Q
  let μ := canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
  have hF : Measurable f := measurable_canonicalSubperiodTerminalDiameterLossAt b r _ hQ
  have hIntegrable (τ σ : Equiv.Perm Label) : Integrable (fun p ↦ (f p : ℝ) / V)
      (canonicalSubperiodLiftedBranchMeasure b (.hardSphere a) l hr τ σ) := by
    refine integral_bounded_on_liftedBranch b (.hardSphere a) hl hr τ σ
      (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hF).div_const V) (M := (b.particles : ℝ) / V) ?_
    intro p
    have hp : f p ≤ b.particles := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) hVol.le
  unfold canonicalSubperiodTerminalTrimmedDiameterCost
  change canonicalSubperiodBranchAverage b (.hardSphere a) T l hr (fun _ _ p ↦ (f p : ℝ) / V) ≤ _
  rw [canonicalSubperiodBranchAverage_eq_integral b (.hardSphere a) T hr (fun p ↦ (f p : ℝ) / V) hIntegrable,
    integral_div]
  have hfN : Measurable (fun p ↦ (f p : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp hF
  have hReal := integral_toReal (μ := μ) hfN.aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ENNReal.natCast_lt_top (n := f p))
  have hL : (∫⁻ p, (f p : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (V * (2 * budget)) := by
    calc
      _ ≤ 2 * ENNReal.ofReal (V * budget) :=
        (lintegral_canonicalSubperiodTerminalDiameterLossAt_le_coldDiameterCount b a T hl hr ht hD hSide hQ).trans
          (mul_le_mul' le_rfl hCount)
      _ = _ := by rw [show V * (2 * budget) = 2 * (V * budget) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  apply (div_le_iff₀ hVol).mpr
  rw [show (∫ p, (f p : ℝ) ∂μ) = (∫⁻ p, (f p : ℝ≥0∞) ∂μ).toReal by simpa only [ENNReal.toReal_natCast] using hReal]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal (mul_nonneg hVol.le (mul_nonneg (by norm_num) hBudget)), mul_comm V] at h
  exact h

set_option maxHeartbeats 1900000 in
/-- A finite-volume cold terminal diameter bound with its explicit
Gaussian, partition, localization and heat-return factors. -/
theorem exists_canonicalSubperiodTerminalTrimmedDiameterCost_le_gaussian :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < b.particles → ∀ {l r : ℝ}, 0 < l → ∀ hr : 0 < r, l + r = T.val⁻¹ / 2 →
      ∀ {R w : ℝ}, let D := subperiodTerminalTrimDiameter R w
      0 ≤ D → D < b.side.val / 2 → ∀ {Q : Set (Torus b.side)}, MeasurableSet Q →
      ∀ V : ℝ, V = (volume : Measure (Torus b.side)).real Q → 0 < V →
      ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ Q → d x ≤ torusDistance b.side x y) →
      ∀ {P heat mass density : ℝ}, 0 ≤ P → 0 ≤ heat → 0 ≤ mass →
      (b.particles : ℝ) / b.side.val ^ 3 ≤ density →
      let v := Interaction.hardSphere a
      let A := b.withParticles (b.particles - 1)
      0 < interactionPartitionFunction A v T → 0 < interactionPartitionFunction b v T →
      Real.exp (r * (canonicalFreeEnergy b v T - canonicalFreeEnergy A v T)) ≤ P →
      freeTorusHeatKernel b.side (r + r) 0 0 ≤ ENNReal.ofReal heat →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(c / 8) * d x ^ 2 / r))) ≤ ENNReal.ofReal mass →
      canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w Q ≤
        2 * (C * Real.exp (-c * D ^ 2 / r) * P * ((density + heat) * mass) / V) := by
  obtain ⟨c, C, hc, hC, hKernel⟩ := exists_bridgeEndpointKernel_coldOutwardDiameter_le
  refine ⟨c, C.toReal, hc, ENNReal.toReal_nonneg, ?_⟩
  rintro ⟨n, L⟩ a T hN
  cases n
  case zero => exact (Nat.not_lt_zero 0 hN).elim
  rename_i m
  intro l r hl hr ht R w D hD hSide Q hQ V hV hVol d hdm hd₀ hd
    P heat mass density hP hHeat hMass hDensity v A hZA hZB hSupport hReturn hEnvelope
  let b : Box := ⟨m + 1, L⟩
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hShort : r < T.val⁻¹ / 2 := by linarith
  let θ := r / T.val⁻¹
  have hθ : 0 ≤ θ := div_nonneg hr.le hβ.le
  have hθ₁ : θ ≤ 1 := (div_le_one₀ hβ).mpr (hShort.le.trans (half_le_self hβ.le))
  let ψ (x : Torus b.side) := Real.exp (-(c / 4) * d x ^ 2 / r)
  let g (x : Torus b.side) := Real.sqrt (ψ x)
  have hψ : Measurable ψ := ((hdm.pow_const 2).const_mul (-(c / 4))).div_const r |>.exp
  have hψ₁ (x : Torus b.side) : ψ x ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hr.le)
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp hψ
  have hg₀ (x) : 0 ≤ g x := Real.sqrt_nonneg _
  have hgEq (x) : g x = Real.exp (-(c / 8) * d x ^ 2 / r) := by
    dsimp only [g, ψ]
    rw [show -(c / 4) * d x ^ 2 / r = (-(c / 8) * d x ^ 2 / r) * 2 by ring,
      Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_nonneg _)]
  have hgMass : (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal mass := by
    simp only [hgEq]
    exact hEnvelope
  have hψMass : (∫⁻ x, ENNReal.ofReal (ψ x)) ≤ ENNReal.ofReal mass :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (show ψ x ≤ g x from by
      have hψ₀ : 0 ≤ ψ x := Real.exp_nonneg _
      calc
        ψ x = Real.sqrt (ψ x ^ 2) := (Real.sqrt_sq hψ₀).symm
        _ ≤ g x := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hψ₀ (sub_nonneg.mpr (hψ₁ x))]))).trans hgMass
  let q := C * ENNReal.ofReal (Real.exp (-c * D ^ 2 / r))
  have hQk (p : LabelledEndpoints (b.withParticles 1)) : bridgeEndpointKernel (b.withParticles 1) r
      ((coldOutwardDiameterTest b Q D).indicator (1 : ConfigurationPath 1 b.side → ℝ≥0∞)) p ≤
      q * coldSingletonLocalizedHeatTest b r ψ p := by
    simpa only [coldOutwardDiameterTest, Pi.one_def, one_mul, q, ψ, Box.withParticles] using
      hKernel b hr hQ hD d hd₀ hd 1 p
  let α : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hTest := lintegral_canonicalMarkedColdUnorderedWeight_singleton_le_partitionNormalizedCuts b a T m α hr hShort
    (measurable_const.indicator (measurableSet_coldOutwardDiameterTest b hQ D)) q hr hψ
    (fun _ ↦ Real.exp_nonneg _) hψ₁ hQk hZA hZB
  change (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard 1,
    ∏ i ∈ J, (coldOutwardDiameterTest b Q D).indicator (1 : ConfigurationPath 1 b.side → ℝ≥0∞)
      (MarkedSegment.singleSegment (canonicalMarkedColdArm b T r hr hShort false p) i)
      ∂canonicalMarkedLoopMeasure b v T α) ≤ _ at hTest
  rw [← lintegral_coldDiameterCount_eq_markedSingleton b a T α hr hShort hQ D] at hTest
  simp only [coldOrderedPositionWeight_singleton_eq_cutFieldSum] at hTest
  let U := ENNReal.ofReal ((density + heat) * mass)
  have hL₀ : 0 ≤ b.side.val ^ 3 := pow_nonneg L.property.le _
  have hDensity₀ : 0 ≤ density := (div_nonneg (Nat.cast_nonneg _) hL₀).trans hDensity
  have hBathDensity : (A.particles : ℝ) / A.side.val ^ 3 ≤ density :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hL₀).trans hDensity
  have hFullCut : (∫⁻ X, ENNReal.ofReal (cutFieldSum b g X) ∂canonicalCutLaw b v T) ≤ U := by
    rw [lintegral_canonicalCutLaw_cutFieldSum_eq_density b v T hZB hg hg₀]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hDensity) hgMass).trans ?_
    rw [← ENNReal.ofReal_mul hDensity₀]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hBathCut : freeTorusHeatKernel b.side (r + r) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
      (∫⁻ X, ENNReal.ofReal (cutFieldSum A g X) ∂canonicalCutLaw A v T) ≤ U := by
    rw [lintegral_canonicalCutLaw_cutFieldSum_eq_density A v T hZA hg hg₀]
    refine (add_le_add (mul_le_mul' hReturn hψMass)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hBathDensity) hgMass)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hDensity₀]
    rw [← ENNReal.ofReal_mul hHeat, ← ENNReal.ofReal_add (mul_nonneg hHeat hMass) (mul_nonneg hDensity₀ hMass)]
    congr 1
    ring
  have hWeighted : ENNReal.ofReal (1 - θ) * U + ENNReal.ofReal θ * U = U := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ₁) hθ, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have hPartition := (canonicalPartitionRatio_rpow_le_of_freeEnergy_difference A b v T hr.le hZA hZB le_rfl).trans hSupport
  let M := C.toReal * Real.exp (-c * D ^ 2 / r) * P * ((density + heat) * mass)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hCount : (∫⁻ ω, coldDiameterCount b Q D ω
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤ ENNReal.ofReal M := by
    refine hTest.trans ((mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPartition))
      (add_le_add (mul_le_mul' le_rfl hFullCut) (mul_le_mul' le_rfl hBathCut))).trans_eq ?_)
    rw [hWeighted]
    dsimp only [q, U, M]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal * Real.exp (-c * D ^ 2 / r) * P),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal * Real.exp (-c * D ^ 2 / r)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
  apply canonicalSubperiodTerminalTrimmedDiameterCost_le_of_coldDiameterBudget b a T hl hr ht hD hSide hQ
    (hV ▸ hVol) (div_nonneg hM hVol.le)
  rw [← hV, mul_comm V, div_mul_cancel₀ _ hVol.ne']
  exact hCount

set_option maxHeartbeats 2200000 in
/-- The terminal diameter cost is uniformly small on the physical mesh
subdivisions when the short time fraction parameter tends to zero. -/
theorem exists_canonicalSubperiodTerminalTrimmedDiameterCost_le_on_mesh
    {ε : ℝ} (hε : 0 < ε) :
    ∃ threshold > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) threshold,
      ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) {m n : ℕ},
      0 < m → 0 < n → 0 < b.particles → (b.particles : ℝ) / b.side.val ^ 3 ≤ 2 →
      let v := Interaction.hardSphere a
      let A := b.withParticles (b.particles - 1)
      0 < interactionPartitionFunction A v T → 0 < interactionPartitionFunction b v T →
      let R := torusMeshWidth b.side m
      let r := t₀ * R ^ 2
      let l := T.val⁻¹ / 2 - r
      let w := t₀ ^ (1 / 4 : ℝ)
      let width := torusTerminalCubeWidth b.side m n w
      1 ≤ R → 0 < l → r * (canonicalFreeEnergy b v T - canonicalFreeEnergy A v T) ≤ 1 →
      (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 → 2 * width ≤ t₀ ^ 2 * R →
      ∀ (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n) (hr : 0 < r),
        canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w
          (torusTerminalCube b.side site w cell) ≤ ε := by
  obtain ⟨c, C, hc, hC, hCost⟩ := exists_canonicalSubperiodTerminalTrimmedDiameterCost_le_gaussian
  obtain ⟨H, hH, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let G := Real.exp (2 + 1 / (4 * ((c / 8) / 1)))
  let K := 2 * C * Real.exp 1 * ((2 + H) * (G * 216 * 64))
  have hLimit : Tendsto (fun x : ℝ ↦ K * (x ^ (15 : ℕ) * Real.exp (-(c / 4) * x))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((15 : ℕ) : ℝ) (c / 4) (by positivity)).const_mul K
    simpa only [mul_zero, Real.rpow_natCast] using h
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hLimit.eventually_lt_const hε)
  let Z := max 1 Y
  have hZ : 0 < Z := one_pos.trans_le (le_max_left _ _)
  let threshold := min ((1 / 4 : ℝ) ^ 4) (Z⁻¹ ^ 2)
  refine ⟨threshold, lt_min (by norm_num) (pow_pos (inv_pos.mpr hZ) _), ?_⟩
  intro t₀ ht b a T m n hm hn hN hDensity v A hZA hZB R r l w width hR₁ hl hSupport hWidthLo hWidthHi site cell hr
  have ht₀ := ht.1
  have htSmall := ht.2.le.trans (min_le_left _ _)
  have htHalf := htSmall.trans (by norm_num : ((1 / 4 : ℝ) ^ 4) ≤ 1 / 2)
  have htOne := htHalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have htSq : t₀ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht₀.le htOne 2
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hRside : R ≤ b.side.val := div_le_self b.side.property.le (by exact_mod_cast hm)
  have hWidth : w ≤ 1 / 4 := by
    have h := Real.rpow_le_rpow ht₀.le htSmall (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h
    norm_num at h
    exact h
  have hw₀ : 0 ≤ w := Real.rpow_nonneg ht₀.le _
  have hwHalf : w < 1 / 2 := hWidth.trans_lt (by norm_num)
  let D := subperiodTerminalTrimDiameter R w
  have hD : 0 ≤ D := le_min (by positivity) (by positivity)
  have hDside : D < b.side.val / 2 := (min_le_left _ _).trans_lt
    (by linarith only [hRside, b.side.property] : R / 8 < b.side.val / 2)
  let x := (Real.sqrt t₀)⁻¹
  have hsqrt := Real.sqrt_pos.2 ht₀
  have hx : 0 < x := inv_pos.mpr hsqrt
  have hx₁ : 1 ≤ x := (one_le_inv₀ hsqrt).mpr (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt htOne)
  have hZY : Y ≤ x := by
    have h := Real.sqrt_le_sqrt (ht.2.le.trans (min_le_right ((1 / 4 : ℝ) ^ 4) (Z⁻¹ ^ 2)))
    rw [Real.sqrt_sq (inv_nonneg.mpr hZ.le)] at h
    have hInv := (inv_le_inv₀ (inv_pos.mpr hZ) hsqrt).2 h
    rw [inv_inv] at hInv
    exact (le_max_right _ _).trans hInv
  have hExponent : -c * D ^ 2 / r = -(c / 4) * x := by
    have hD' : D = w * R / 2 := min_eq_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hWidth hR.le])
    have hwSq : w ^ 2 = Real.sqrt t₀ := by
      unfold w
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht₀.le, Real.sqrt_eq_rpow]
      norm_num
    rw [hD']
    dsimp only [r, x]
    rw [div_pow, mul_pow, hwSq, show t₀ * R ^ 2 = (Real.sqrt t₀) ^ 2 * R ^ 2 by rw [Real.sq_sqrt ht₀.le]]
    field_simp [hR.ne', hsqrt.ne']
    norm_num
  let Q := torusTerminalCube b.side site w cell
  let V := (volume : Measure (Torus b.side)).real Q
  have hwidth : 0 < width := torusTerminalCubeWidth_pos b.side hm hn hwHalf
  have hV : V = width ^ 3 := by
    unfold V Measure.real
    rw [volume_torusTerminalCube b.side hm hn site cell hw₀ hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg hwidth.le _)]
  have hV₀ : 0 < V := hV.symm ▸ pow_pos hwidth 3
  have hQ : MeasurableSet Q := measurableSet_torusTerminalCube b.side site w cell
  have hQne : Q.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    simp [V, h] at hV₀
  obtain ⟨z, hz⟩ := hQne
  let center (_ : Fin 1) := z
  let d := coldCoverDistance b.side (2 * R) center
  have hd := (continuous_coldCoverDistance b.side (2 * R) center).measurable
  have hdx (x y : Torus b.side) (hy : y ∈ Q) : d x ≤ torusDistance b.side x y := by
    apply coldCoverDistance_le_torusDistance
    refine ⟨0, (torusDistance_le_of_mem_torusTerminalCube b.side site cell hwHalf.le hz hy).trans_lt ?_⟩
    have h₁ : t₀ ^ 2 * R ≤ R := by simpa only [one_mul] using mul_le_mul_of_nonneg_right htSq hR.le
    exact (hWidthHi.trans h₁).trans_lt (by linarith only [hR])
  have hrScale : r ≤ 1 * R ^ 2 := mul_le_mul_of_nonneg_right htOne (sq_nonneg _)
  let mass := G * (6 * R) ^ 3
  have hEnvelope : (∫⁻ y, ENNReal.ofReal (Real.exp (-(c / 8) * d y ^ 2 / r))) ≤ ENNReal.ofReal mass := by
    have h := lintegral_coldCoverGaussian_le b.side center (by positivity : 0 < c / 8)
      (by norm_num : (0 : ℝ) < 1) hr hR hrScale 2
    simpa only [Fintype.card_fin, Nat.cast_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] using h
  have hRpow : 1 ≤ R ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hR₁ 2
  have hrLo : t₀ ≤ r := le_mul_of_one_le_right ht₀.le hRpow
  have hrSide : r + r ≤ b.side.val ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right htHalf (sq_nonneg R)
    have h₂ := pow_le_pow_left₀ hR.le hRside 2
    dsimp only [r]
    linarith
  let heat := H * x ^ 3
  have hReturn : freeTorusHeatKernel b.side (r + r) 0 0 ≤ ENNReal.ofReal heat := by
    have h := hHeat b.side (add_pos hr hr) hrSide 0 0
    have hZero : torusDistance b.side 0 0 = 0 := by simp [torusDistance]
    rw [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hS := Real.sqrt_le_sqrt (hrLo.trans (le_add_of_nonneg_right hr.le))
    calc
      _ ≤ H / (Real.sqrt t₀) ^ 3 := div_le_div_of_nonneg_left hH (pow_pos hsqrt _) (pow_le_pow_left₀ hsqrt.le hS 3)
      _ = heat := by dsimp only [heat, x]; rw [div_eq_mul_inv, inv_pow]
  have hMass₀ : 0 ≤ mass := by dsimp only [mass, G]; positivity
  have hHeat₀ : 0 ≤ heat := mul_nonneg hH (pow_nonneg hx.le _)
  have hClock : l + r = T.val⁻¹ / 2 := sub_add_cancel _ _
  have hBound := hCost b a T hN hl hr hClock hD hDside hQ V rfl hV₀ d hd
    (coldCoverDistance_nonneg b.side (2 * R) center) hdx (Real.exp_nonneg 1) hHeat₀ hMass₀ hDensity hZA hZB
    (Real.exp_le_exp.mpr hSupport) hReturn hEnvelope
  have hMw : mass / V ≤ (G * 216 * 64) * x ^ 12 := by
    apply (div_le_iff₀ hV₀).mpr
    have hCancel : x ^ 12 * (t₀ ^ 2 * R / 4) ^ 3 = R ^ 3 / 64 := by
      dsimp only [x]
      rw [show t₀ ^ 2 * R / 4 = (Real.sqrt t₀) ^ 4 * R / 4 by
        rw [show (Real.sqrt t₀) ^ 4 = ((Real.sqrt t₀) ^ 2) ^ 2 by ring, Real.sq_sqrt ht₀.le]]
      field_simp [hsqrt.ne']
      ring
    calc
      mass = (G * 216 * 64) * x ^ 12 * (t₀ ^ 2 * R / 4) ^ 3 := by
        rw [mul_assoc, hCancel]
        dsimp only [mass]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWidthLo.trans_eq hV.symm) (by dsimp only [G]; positivity)
  have hxPow : 1 ≤ x ^ 3 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx₁ 3
  have hSumHeat : 2 + heat ≤ (2 + H) * x ^ 3 := by
    dsimp only [heat]
    nlinarith only [hxPow]
  refine hBound.trans ?_
  rw [hExponent]
  calc
    _ = 2 * C * Real.exp (-(c / 4) * x) * Real.exp 1 * ((2 + heat) * (mass / V)) := by ring
    _ ≤ 2 * C * Real.exp (-(c / 4) * x) * Real.exp 1 * (((2 + H) * x ^ 3) * ((G * 216 * 64) * x ^ 12)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hSumHeat hMw (div_nonneg hMass₀ hV₀.le) (by positivity)) (by positivity)
    _ = K * (x ^ 15 * Real.exp (-(c / 4) * x)) := by dsimp only [K]; ring
    _ ≤ ε := (hY x hZY).le

end
end BoseEinstein
