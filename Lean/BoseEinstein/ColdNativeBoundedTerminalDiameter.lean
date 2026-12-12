import BoseEinstein.ColdNativeSoftSpectral
import BoseEinstein.ColdNativeTerminalDiameter
import BoseEinstein.ColdNativeSoftMoment
import BoseEinstein.ColdNativeRoundedTerminalDiameter

/-! # Physical terminal diameter control for bounded repulsions -/
namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology ComplexConjugate InnerProductSpace

open private map_canonicalLoopMeasure_closing_eq_cut from BoseEinstein.CanonicalSubperiodActualShortageReduction
open private subperiodDiameterEvent from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private integral_bounded_on_liftedBranch from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
open private coldDiameterCount coldDiameterCount_eq_sum measurable_coldDiameterCount coldDiameterCount_relabel
  lintegral_canonicalCutLaw_cutFieldSum_eq_density coldOrderedPositionWeight_singleton_eq_cutFieldSum
  from BoseEinstein.ColdNativeTerminalDiameter

open private unrestrictedSectorEmbedding
  lintegral_boundedColdRemovedArcKernel_realRankOneProduct from BoseEinstein.ColdNativeSoftSpectral
open private coldJoinedConfiguration from BoseEinstein.CanonicalColdAdjointTensor
open private countable_boundedEigenIndex from BoseEinstein.CanonicalTerminalBoundedPosition
open private smearedArcWave measurable_smearedArcWave norm_smearedArcWave_le from BoseEinstein.CanonicalMarkedColdSmearedTrace
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private lintegral_configuration_prod from BoseEinstein.CanonicalMarkedColdHeatProduct
open private ofReal_norm_integral_weighted_sq_le lintegral_coldOrderedPositionWeight
  measurable_coldOrderedPositionWeight from BoseEinstein.CanonicalColdNormalHeat
open private ofReal_tsum_div_le from BoseEinstein.CanonicalColdSingletonAntiHeat
open private ofReal_weighted_add_le from BoseEinstein.CanonicalColdSingletonAffineHeat

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Label" => Fin b.particles
local notation "Path" => ConfigurationPath 1 b.side

set_option maxHeartbeats 1800000 in
/-- A large lifted arm is detected by its outward projected short arc when
the threshold is below half a torus side. The two sides have the same
canonical marginal, and a rejected label is charged at most once per side. -/
theorem lintegral_canonicalSubperiodTerminalDiameterLossAt_le_nativeColdDiameterCount
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {D : ℝ} (hD : 0 ≤ D) (hSide : D < b.side.val / 2)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∫⁻ p : Lift, (canonicalSubperiodTerminalDiameterLossAt b r D Q p : ℝ≥0∞)
      ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤
      2 * ∫⁻ ω, ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b Q D) ω).card : ℝ≥0∞)
        ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r) := by
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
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
    let ν := canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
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
        lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_nativeColdArcDensity b v T hl hr ht 0
          (measurable_coldDiameterCount b hQ D) (coldDiameterCount_relabel b Q D),
        lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_nativeColdArcDensity b v T hl hr ht 1
          (measurable_coldDiameterCount b hQ D) (coldDiameterCount_relabel b Q D), two_mul]
      rfl

private theorem lintegral_nativeColdDiameterCount_eq_markedSingleton
    (α : Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (D : ℝ) :
    (∫⁻ ω, coldDiameterCount b Q D ω
        ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) =
      ∫⁻ p, ∑ J ∈ (Finset.univ : Finset Label).powersetCard 1,
        ∏ i ∈ J, (coldOutwardDiameterTest b Q D).indicator (1 : Path → ℝ≥0∞)
          (MarkedSegment.singleSegment (canonicalMarkedColdArm b T r hr hShort false p) i)
        ∂canonicalMarkedLoopMeasure b v T α := by
  rw [lintegral_canonicalSubperiodArcDensity_eq_marked b v T α r hr hShort (measurable_coldDiameterCount b hQ D)]
  apply lintegral_congr
  intro p
  rw [coldDiameterCount_eq_sum, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]



set_option maxHeartbeats 1400000 in
/-- The mean loss in the terminal cube is bounded by twice the
single-side mean, divided by the same physical cube's volume. -/
theorem canonicalSubperiodTerminalTrimmedDiameterCost_le_of_nativeColdDiameterBudget
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {R w : ℝ} (hD : 0 ≤ subperiodTerminalTrimDiameter R w)
    (hSide : subperiodTerminalTrimDiameter R w < b.side.val / 2)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (hVol : 0 < (volume : Measure (Torus b.side)).real Q)
    {budget : ℝ} (hBudget : 0 ≤ budget)
    (hCount : (∫⁻ ω, ((canonicalHalfTestedLabels b
      (coldOutwardDiameterTest b Q (subperiodTerminalTrimDiameter R w)) ω).card : ℝ≥0∞)
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) ≤
      ENNReal.ofReal ((volume : Measure (Torus b.side)).real Q * budget)) :
    canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w Q ≤ 2 * budget := by
  let f := canonicalSubperiodTerminalDiameterLossAt b r (subperiodTerminalTrimDiameter R w) Q
  let V := (volume : Measure (Torus b.side)).real Q
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
  have hF : Measurable f := measurable_canonicalSubperiodTerminalDiameterLossAt b r _ hQ
  have hIntegrable (τ σ : Equiv.Perm Label) : Integrable (fun p ↦ (f p : ℝ) / V)
      (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) := by
    refine integral_bounded_on_liftedBranch b v hl hr τ σ
      (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hF).div_const V) (M := (b.particles : ℝ) / V) ?_
    intro p
    have hp : f p ≤ b.particles := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) hVol.le
  unfold canonicalSubperiodTerminalTrimmedDiameterCost
  change canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦ (f p : ℝ) / V) ≤ _
  rw [canonicalSubperiodBranchAverage_eq_integral b v T hr (fun p ↦ (f p : ℝ) / V) hIntegrable,
    integral_div]
  have hfN : Measurable (fun p ↦ (f p : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp hF
  have hReal := integral_toReal (μ := μ) hfN.aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ENNReal.natCast_lt_top (n := f p))
  have hL : (∫⁻ p, (f p : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (V * (2 * budget)) := by
    calc
      _ ≤ 2 * ENNReal.ofReal (V * budget) :=
        (lintegral_canonicalSubperiodTerminalDiameterLossAt_le_nativeColdDiameterCount b v T hl hr ht hD hSide hQ).trans
          (mul_le_mul' le_rfl hCount)
      _ = _ := by rw [show V * (2 * budget) = 2 * (V * budget) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  apply (div_le_iff₀ hVol).mpr
  rw [show (∫ p, (f p : ℝ) ∂μ) = (∫⁻ p, (f p : ℝ≥0∞) ∂μ).toReal by simpa only [ENNReal.toReal_natCast] using hReal]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal (mul_nonneg hVol.le (mul_nonneg (by norm_num) hBudget)), mul_comm V] at h
  exact h



set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The adjoint of the bounded-interaction annihilation product is the
bosonic projection of the adjoining wave, with the physical falling-factorial normalization. -/
theorem boundedColdSmearedAnnihilationProduct_adjoint_eq_tensor (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side)))
    (g₀ : Fin k → Torus b.side → ℂ)
    {M N : ℝ} (hM : 0 ≤ M) (hg : ∀ i, Measurable (g₀ i)) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M)
    (hgEq : ∀ i, g i =ᵐ[volume] g₀ i) (u : BosonicL2 (b.withParticles m))
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F) (hFB : ∀ X, ‖F X‖ ≤ N)
    (hFEq : u.val =ᵐ[volume] F) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D : BosonicL2 B →L[ℂ] BosonicL2 A :=
      boundedColdSmearedAnnihilationProduct b m k g
    let U := (memLp_coldUnprojectedCreationWave b m k hg hF hgB hFB).toLp
      (coldUnprojectedCreationWave b m k g₀ F)
    ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B) (F := BosonicL2 A) D u =
      (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) •
        (bosonicSubmodule B).orthogonalProjectionOnto U := by
  intro A B D U
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let X := Configuration A
  let Z := Configuration (b.withParticles k)
  let μ : Measure X := volume
  let ν : Measure Z := volume
  let J := coldJoinedConfiguration b m k
  let c : ℂ := Real.sqrt ((m + k).descFactorial k : ℝ)
  let e := boundedEigenbasis B v
  have hJ : MeasurePreserving J (μ.prod ν) volume := joinConfiguration_preserving m k b.side
  have hU : U =ᵐ[volume] coldUnprojectedCreationWave b m k g₀ F :=
    (memLp_coldUnprojectedCreationWave b m k hg hF hgB hFB).coeFn_toLp
  have hN : 0 ≤ N := (norm_nonneg (F 0)).trans (hFB 0)
  apply e.repr.injective
  ext j
  simp only [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_smul_right (𝕜 := ℂ) (E := BosonicL2 B),
    (bosonicSubmodule B).inner_orthogonalProjectionOnto_eq_of_mem_left]
  obtain ⟨K, G, hG, hGB, hGEq⟩ := exists_bounded_softEigenvector_representative B v j
  have hK : 0 ≤ K := (norm_nonneg (G 0)).trans (hGB 0)
  let S := smearedArcWave b k g₀
  let V (p : X × Z) := conj (S p.2) * G (J p)
  have hV : Measurable V :=
    (Complex.continuous_conj.measurable.comp ((measurable_smearedArcWave b k hg).comp measurable_snd)).mul
      (hG.comp hJ.measurable)
  have hVB (p : X × Z) : ‖V p‖ ≤ M ^ k * K := by
    unfold V
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_smearedArcWave_le b k hgB _) (hGB _) (norm_nonneg _) (pow_nonneg hM _)
  have hDV : (D (e j)).val =ᵐ[μ] fun Y ↦ c * ∫ z, V (Y, z) ∂ν := by
    change (D (e j)).val =ᵐ[μ] fun Y ↦ c * ∫ z : Z, conj (S z) *
      G (joinConfiguration m k b.side (Y, z)) ∂ν
    simpa only [c, S, smearedArcWave, map_prod, D, boundedColdSmearedAnnihilationProduct,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using
      hardSphereSmearedAnnihilationProduct_ae_of_bounded b (-1) m k g g₀ M hM hg hgB hgEq
        (unrestrictedSectorEmbedding B (e j))
        G K hK hG hGB hGEq
  let R (p : X × Z) := conj (V p) * F p.1
  have hR : Integrable R (μ.prod ν) := by
    refine (integrable_const ((M ^ k * K) * N)).mono'
      ((Complex.continuous_conj.measurable.comp hV).mul (hF.comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    unfold R
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hVB p) (hFB p.1) (norm_nonneg _) (mul_nonneg (pow_nonneg hM _) hK)
  change ⟪(D (e j)).val, u.val⟫_ℂ = c * ⟪(e j).val, U⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ Y : X, c * (∫ z : Z, R (Y, z) ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hDV, hFEq] with Y hY hFY
      rw [hY, hFY, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      change F Y * (c * conj (∫ z : Z, V (Y, z) ∂ν)) = c * ∫ z : Z, R (Y, z) ∂ν
      have hConj : conj (∫ z : Z, V (Y, z) ∂ν) = ∫ z : Z, conj (V (Y, z)) ∂ν := by
        simpa only [Complex.conjCLE_apply] using
          (Complex.conjCLE.integral_comp_comm (fun z : Z ↦ V (Y, z)) (μ := ν)).symm
      rw [hConj]
      change _ = c * ∫ z : Z, conj (V (Y, z)) * F Y ∂ν
      rw [integral_mul_const]
      ring
    _ = c * ∫ p : X × Z, R p ∂μ.prod ν := by
      rw [integral_const_mul, integral_prod R hR]
    _ = _ := by
      rw [← hJ.integral_comp J.measurableEmbedding]
      apply congrArg (c * ·)
      apply integral_congr_ae
      filter_upwards [hJ.quasiMeasurePreserving.ae hU, hJ.quasiMeasurePreserving.ae hGEq] with p hpU hpG
      change U (J p) = coldUnprojectedCreationWave b m k g₀ F (J p) at hpU
      change (e j).val (J p) = G (J p) at hpG
      rw [RCLike.inner_apply, hpU, hpG, coldUnprojectedCreationWave,
        show splitConfiguration m k b.side (J p) = p from J.symm_apply_apply p]
      simp only [R, V, S, map_mul, starRingEnd_self_apply]
      ring

set_option maxHeartbeats 1500000 in
/-- The bounded representative of a bounded-repulsion Gibbs state can be chosen
pointwise invariant under every physical particle relabelling. -/
theorem exists_bounded_pointwiseSymmetric_softEigenbasis (b : Box) (v : BoundedRepulsion)
    (j : BoundedEigenIndex b v) :
    ∃ (C : ℝ) (F : Configuration b → ℂ), 0 ≤ C ∧ Measurable F ∧
      (∀ X, ‖F X‖ ≤ C) ∧ ((boundedEigenbasis b v j).val =ᵐ[volume] F) ∧
      (∀ τ X, F (relabelConfiguration b τ X) = F X) := by
  obtain ⟨C, G, hG, hGB, hGEq⟩ := exists_bounded_softEigenvector_representative b v j
  let u := (boundedEigenbasis b v j).val
  let d := (b.particles.factorial : ℂ)
  let F (X : Configuration b) := d⁻¹ *
    ∑ σ : Equiv.Perm (Fin b.particles), G (relabelConfiguration b σ X)
  have hC : 0 ≤ C := (norm_nonneg (G 0)).trans (hGB 0)
  have hF : Measurable F :=
    (Finset.measurable_fun_sum _ fun σ _ ↦ hG.comp (relabelConfiguration b σ).measurable).const_mul _
  have hd : (b.particles.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd' : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hNorm (X : Configuration b) : ‖F X‖ ≤ C := by
    unfold F
    rw [norm_mul, norm_inv, show ‖d‖ = (b.particles.factorial : ℝ) from Complex.norm_natCast _]
    calc
      _ ≤ (b.particles.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
          ‖G (relabelConfiguration b σ X)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (b.particles.factorial : ℝ)⁻¹ * ∑ _ : Equiv.Perm (Fin b.particles), C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hGB _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have hBos := (mem_bosonicSubmodule b u).mp (boundedEigenbasis b v j).property
  have hAgree (σ : Equiv.Perm (Fin b.particles)) :
      ∀ᵐ X ∂(volume : Measure (Configuration b)), G (relabelConfiguration b σ X) = u X := by
    filter_upwards [(measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae hGEq, hBos σ]
      with X hG' hU
    have hEq : (fun i ↦ X (σ i)) = relabelConfiguration b σ X :=
      (funext (relabelConfiguration_apply b σ X)).symm
    exact hG'.symm.trans (show u (relabelConfiguration b σ X) = u X from hEq ▸ hU)
  refine ⟨C, F, hC, hF, hNorm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hAgree] with X hX
    change u X = F X
    simp only [F, hX, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact (show d⁻¹ * (d * u X) = u X by rw [← mul_assoc, inv_mul_cancel₀ hd', one_mul]).symm
  · intro τ X
    have hRelabel (σ : Equiv.Perm (Fin b.particles)) :
        relabelConfiguration b σ (relabelConfiguration b τ X) = relabelConfiguration b (τ * σ) X := by
      funext i
      simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
    unfold F
    simp only [hRelabel]
    exact congrArg (d⁻¹ * ·) (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ G (relabelConfiguration b σ X)))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The first anti-normal degree has a ring contribution and a
position-diagonal string contribution for the bounded-repulsion creator. -/
theorem boundedSingletonCreation_adjoint_norm_sq_le_ring_add_strings
    (b : Box) (m : ℕ) (v : BoundedRepulsion)
    (u : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M)
    (hgB : ∀ x, g x ≤ M) (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ))
    (uBath : BosonicL2 (b.withParticles m)) (F : Configuration (b.withParticles m) → ℂ)
    (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hFB : ∀ X, ‖F X‖ ≤ C)
    (hFEq : uBath.val =ᵐ[volume] F)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D : BosonicL2 B →L[ℂ] BosonicL2 A :=
      boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ u)
    ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B) (F := BosonicL2 A) D) uBath‖ ^ 2 ≤
      (∫ x, g x ^ 2) * (∫ Y, ‖F Y‖ ^ 2) +
        ∑ j : Fin m, (∫ x, g x) * (∫ Y, g (Y j) * ‖F Y‖ ^ 2) := by
  intro A B D
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let G : Fin 1 → Torus b.side → ℂ := fun _ x ↦ (g x : ℂ)
  have hG : ∀ i, Measurable (G i) := fun _ ↦ Complex.continuous_ofReal.measurable.comp hg
  have hGB : ∀ i x, ‖G i x‖ ≤ M := fun _ x ↦ by
    change ‖(g x : ℂ)‖ ≤ M
    rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ x)]
    exact hgB x
  have hAdj := boundedColdSmearedAnnihilationProduct_adjoint_eq_tensor b m 1 v
    (fun _ ↦ u) G hM hG hGB (fun _ ↦ hgEq) uBath F hF hFB hFEq
  dsimp only at hAdj
  change (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B) (F := BosonicL2 A) D) uBath =
    (Real.sqrt ((m + 1).descFactorial 1 : ℝ) : ℂ) • (bosonicSubmodule B).orthogonalProjectionOnto
      ((memLp_coldUnprojectedCreationWave b m 1 hG hF hGB hFB).toLp (coldUnprojectedCreationWave b m 1 G F)) at hAdj
  let V := coldUnprojectedCreationWave b m 1 G F
  let P : ℝ := (((B.particles.factorial : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin B.particles), ∫ X, conj (V X) * V (relabelConfiguration B σ X)).re)
  let R := (∑ i : Fin B.particles, ∫ X, conj (V X) *
    V (relabelConfiguration B (Equiv.swap (Fin.last m) i) X)).re
  have hBound : ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B)
      (F := BosonicL2 A) D) uBath‖ ^ 2 ≤ ((m + 1).descFactorial 1 : ℝ) * P := by
    let W := (memLp_coldUnprojectedCreationWave b m 1 hG hF hGB hFB).toLp V
    have hW : W =ᵐ[volume] V := (memLp_coldUnprojectedCreationWave b m 1 hG hF hGB hFB).coeFn_toLp
    rw [hAdj, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), bosonicProjection_norm_sq_eq_permutation_integral B W V hW]
  have hP : ((m + 1).descFactorial 1 : ℝ) * P = R := by
    rw [Nat.descFactorial_one]
    exact singletonCreation_permutation_sum_eq_swap_sum b m G F hSym
  exact (hBound.trans_eq hP).trans
    (singletonCreation_swap_sum_le_ring_add_strings b m hg hg₀ hgB F hF hC hFB)



private theorem canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace
    (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    {G : Configuration b → ℝ} (hG : Measurable G) :
    ENNReal.ofReal (interactionPartitionFunction b (.bounded v) T) *
        (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw b (.bounded v) T) =
      ∑' j, ENNReal.ofReal (boltzmannWeight (boundedEigenenergy b v) T j) *
        ∫⁻ X, ENNReal.ofReal (G X) * ENNReal.ofReal (‖(boundedEigenbasis b v j).val X‖ ^ 2) := by
  let Z := interactionPartitionFunction b (.bounded v) T
  let w := boltzmannWeight (boundedEigenenergy b v) T
  let f (j : BoundedEigenIndex b v) := (boundedEigenbasis b v j).val
  let _ := countable_boundedEigenIndex b v
  have hCut : canonicalCutLaw b (.bounded v) T = canonicalHalfPositionMeasure b (.bounded v) T := by
    rw [← map_canonicalLoopMeasure_closing_eq_cut b (.bounded v) T]
    exact map_canonicalLoopMeasure_phaseZeroConfiguration b (.bounded v) T
  rw [hCut, canonicalHalfPositionMeasure_bounded_eq_spectralSpatialMeasure, spectralSpatialMeasure, lintegral_sum_measure]
  change ENNReal.ofReal Z * (∑' j : BoundedEigenIndex b v,
    ∫⁻ X, ENNReal.ofReal (G X) ∂volume.withDensity (fun X ↦ ENNReal.ofReal (w j / Z * ‖f j X‖ ^ 2))) = _
  have hTerm (j : BoundedEigenIndex b v) :
      (∫⁻ X, ENNReal.ofReal (G X) ∂volume.withDensity (fun X ↦ ENNReal.ofReal (w j / Z * ‖f j X‖ ^ 2))) =
        (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (w j) *
          ∫⁻ X, ENNReal.ofReal (G X) * ENNReal.ofReal (‖f j X‖ ^ 2)) := by
    have hW : Measurable (fun X ↦ ENNReal.ofReal (‖f j X‖ ^ 2)) :=
      ((Lp.stronglyMeasurable (f j)).measurable.norm.pow_const 2).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _
      (((Lp.stronglyMeasurable (f j)).measurable.norm.pow_const 2).const_mul _).ennreal_ofReal
      hG.ennreal_ofReal]
    have hFactor (X : Configuration b) :
        ENNReal.ofReal (w j / Z * ‖f j X‖ ^ 2) * ENNReal.ofReal (G X) =
        (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (w j) *
          (ENNReal.ofReal (G X) * ENNReal.ofReal (‖f j X‖ ^ 2))) := by
      rw [ENNReal.ofReal_mul (div_nonneg (boltzmannWeight_pos _ _ _).le hZ.le),
        ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
      ac_rfl
    simp_rw [Pi.mul_apply, hFactor]
    let A (X : Configuration b) := ENNReal.ofReal (G X) * ENNReal.ofReal (‖f j X‖ ^ 2)
    have hA : Measurable A := hG.ennreal_ofReal.mul hW
    change (∫⁻ X, (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (w j) * A X)) =
      (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (w j) * ∫⁻ X, A X)
    rw [lintegral_const_mul _ (hA.const_mul _), lintegral_const_mul _ hA]
  simp_rw [hTerm]
  rw [ENNReal.tsum_mul_left, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]

set_option maxHeartbeats 2000000 in
private theorem boundedNormalHeat_smearedNorm_le_weightedPosition (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (z : Configuration (b.withParticles k)) (j : BoundedEigenIndex (b.withParticles (m + k)) v) :
    let B := b.withParticles (m + k)
    let D := boundedColdSmearedAnnihilationProduct b m k (fun i ↦ g (z i))
    let f := (boundedEigenbasis B v j).val
    ENNReal.ofReal (‖D (boundedEigenbasis B v j)‖ ^ 2) ≤
      ((m + k).descFactorial k : ℝ≥0∞) *
        ∫⁻ X : Configuration B, (∏ i : Fin k,
          ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (X (Fin.natAdd m i)) (z i))) *
            ENNReal.ofReal (‖f X‖ ^ 2) := by
  intro B D f
  let A := b.withParticles m
  let P := b.withParticles k
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration P))
  let e := boundedEigenbasis B v j
  let out := (D e).val
  let F (i : Fin k) (x : Torus b.side) := coldLocalizedHeatFeature b.side h ψ x (z i)
  let H (x : Configuration P) := ∏ i, F i (x i)
  have hF (i : Fin k) : Measurable (F i) :=
    (measurable_coldHeatFeature b.side h hψ).comp (measurable_id.prodMk measurable_const)
  have hF₀ (i : Fin k) (x : Torus b.side) : 0 ≤ F i x :=
    mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hH : Measurable H := Finset.measurable_fun_prod _ fun i _ ↦ (hF i).comp (measurable_pi_apply i)
  have hH₀ (x : Configuration P) : 0 ≤ H x := Finset.prod_nonneg (fun i _ ↦ hF₀ i (x i))
  have hEH (x : Configuration P) : ENNReal.ofReal (H x) = ∏ i, ENNReal.ofReal (F i (x i)) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hF₀ i (x i))
  have hH₁ : (∫⁻ x : Configuration P, ENNReal.ofReal (H x) ∂ν) ≤ 1 := by
    simp_rw [hEH]
    rw [lintegral_configuration_prod b k (fun i x ↦ ENNReal.ofReal (F i x)) (fun i ↦ (hF i).ennreal_ofReal)]
    exact Finset.prod_le_one (fun i _ ↦ lintegral_coldLocalizedHeatFeature_col_le_one b.side hh hψB (z i))
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hFBound (i : Fin k) (x : Torus b.side) : ‖(F i x : ℂ)‖ ≤ C.toReal := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hF₀ _ _)]
    change Real.sqrt (ψ x) * (freeTorusHeatKernel b.side h x (z i)).toReal ≤ _
    have hR : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hR).trans (ENNReal.toReal_mono hC (hHeat x (z i)))
  obtain ⟨N, f₀, hf₀, hfB, hfEq⟩ := exists_bounded_softEigenvector_representative B v j
  have hfEq' : f =ᵐ[volume] f₀ := hfEq
  have hJoin := joinConfiguration_preserving m k b.side
  let J := joinConfiguration m k b.side
  let Q (Y : Configuration A) (x : Configuration P) := f₀ (J (Y, x))
  have hQ (Y : Configuration A) : Measurable (Q Y) :=
    hf₀.comp (hJoin.measurable.comp (measurable_const.prodMk measurable_id))
  have hN : 0 ≤ N := (norm_nonneg (f₀ 0)).trans (hfB 0)
  have hOut := hardSphereSmearedAnnihilationProduct_ae_of_bounded b (-1) m k
    (fun i ↦ g (z i)) (fun i x ↦ (F i x : ℂ)) C.toReal ENNReal.toReal_nonneg
    (fun i ↦ Complex.continuous_ofReal.measurable.comp (hF i)) hFBound (fun i ↦ hg (z i))
    (unrestrictedSectorEmbedding B e) f₀ N hN hf₀ hfB hfEq'
  let n := (m + k).descFactorial k
  have hPt : ∀ᵐ Y ∂μ, ENNReal.ofReal (‖out Y‖ ^ 2) ≤
      (n : ℝ≥0∞) * ∫⁻ x : Configuration P, ENNReal.ofReal (H x) * ENNReal.ofReal (‖Q Y x‖ ^ 2) ∂ν := by
    filter_upwards [hOut] with Y hY
    have hEq (x : Configuration P) : (∏ i, conj (F i (x i) : ℂ)) * f₀ (J (Y, x)) =
        (H x : ℂ) * Q Y x := by
      simp only [Complex.conj_ofReal, H, Complex.ofReal_prod, Q]
    change out Y = ((Real.sqrt (n : ℝ)) : ℂ) *
      ∫ x : Configuration P, (∏ i, conj (F i (x i) : ℂ)) * f₀ (J (Y, x)) ∂ν at hY
    simp_rw [hEq] at hY
    rw [hY, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl ((ofReal_norm_integral_weighted_sq_le ν hH hH₀ (hQ Y)).trans
      (mul_le_of_le_one_left' hH₁))
  rw [show ‖D e‖ = ‖out‖ from rfl, ← lintegral_ofReal_sq_norm_Lp out]
  refine (lintegral_mono_ae hPt).trans_eq ?_
  let U (p : Configuration A × Configuration P) :=
    ENNReal.ofReal (H p.2) * ENNReal.ofReal (‖f₀ (J p)‖ ^ 2)
  have hU : Measurable U := (hH.ennreal_ofReal.comp measurable_snd).mul
    ((((hf₀.comp hJoin.measurable).norm).pow_const 2).ennreal_ofReal)
  have hRow : Measurable (fun Y : Configuration A ↦ ∫⁻ x : Configuration P, U (Y, x) ∂ν) :=
    hU.lintegral_prod_right'
  change (∫⁻ Y : Configuration A, (n : ℝ≥0∞) * (∫⁻ x : Configuration P, U (Y, x) ∂ν) ∂μ) = _
  rw [lintegral_const_mul _ hRow, ← lintegral_prod U hU.aemeasurable]
  have hW : Measurable (fun X : Configuration B ↦ (∏ i : Fin k, ENNReal.ofReal (F i (X (Fin.natAdd m i)))) *
      ENNReal.ofReal (‖f₀ X‖ ^ 2)) :=
    (Finset.measurable_fun_prod _ fun i _ ↦ (hF i).ennreal_ofReal.comp (measurable_pi_apply (Fin.natAdd m i))).mul
      ((hf₀.norm.pow_const 2).ennreal_ofReal)
  apply congrArg ((n : ℝ≥0∞) * ·)
  calc
    _ = ∫⁻ p, (∏ i, ENNReal.ofReal (F i (J p (Fin.natAdd m i)))) * ENNReal.ofReal (‖f₀ (J p)‖ ^ 2) ∂μ.prod ν := by
      apply lintegral_congr
      intro p
      change ENNReal.ofReal (H p.2) * ENNReal.ofReal (‖f₀ (J p)‖ ^ 2) = _
      rw [hEH]
      simp only [J, joinConfiguration, Fin.addCases_right]
    _ = ∫⁻ X : Configuration B, (∏ i, ENNReal.ofReal (F i (X (Fin.natAdd m i)))) * ENNReal.ofReal (‖f₀ X‖ ^ 2) :=
      hJoin.lintegral_comp hW
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hfEq'] with X hX
      rw [hX]

set_option maxHeartbeats 3000000 in
private theorem exists_boundedNormalHeat_smearedNorm_measurable_bound
    (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (j : BoundedEigenIndex (b.withParticles (m + k)) v) :
    let B := b.withParticles (m + k)
    ∃ U : Configuration (b.withParticles k) → ℝ≥0∞, Measurable U ∧
      (∀ z, ENNReal.ofReal (‖boundedColdSmearedAnnihilationProduct b m k
        (fun i ↦ g (z i)) (boundedEigenbasis B v j)‖ ^ 2) ≤ U z) ∧
      (∫⁻ z, U z) = ∫⁻ X : Configuration B,
        ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X) *
          ENNReal.ofReal (‖(boundedEigenbasis B v j).val X‖ ^ 2) := by
  intro B
  let P := Configuration (b.withParticles k)
  let X := Configuration B
  let ν := (volume : Measure P)
  let μ := (volume : Measure X)
  let I : Fin k ↪ Fin B.particles := ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
  let n := ((m + k).descFactorial k : ℝ≥0∞)
  let F (x z : Torus b.side) := ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ x z)
  let f := (boundedEigenbasis B v j).val
  let W (p : P × X) := (∏ i, F (p.2 (I i)) (p.1 i)) * ENNReal.ofReal (‖f p.2‖ ^ 2)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_coldHeatFeature b.side h hψ).ennreal_ofReal
  have hCoords (i : Fin k) : Measurable (fun p : P × X ↦ (p.2 (I i), p.1 i)) :=
    ((measurable_pi_apply (I i)).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
  have hProd : Measurable (fun p : P × X ↦ ∏ i, F (p.2 (I i)) (p.1 i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ hF.comp (hCoords i)
  have hW : Measurable W :=
    hProd.mul (((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal.comp measurable_snd)
  have hRows : Measurable (fun z : P ↦ ∫⁻ x : X, W (z, x) ∂μ) := hW.lintegral_prod_right'
  have hfB : IsBosonic B f := (mem_bosonicSubmodule B f).mp (boundedEigenbasis B v j).property
  have hRow (x : X) :
      (∫⁻ z : P, W (z, x) ∂ν) =
        (∏ i, ENNReal.ofReal (Real.sqrt (ψ (x (I i))))) * ENNReal.ofReal (‖f x‖ ^ 2) := by
    have hFi (i : Fin k) : Measurable (F (x (I i))) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hPi : Measurable (fun z : P ↦ ∏ i, F (x (I i)) (z i)) :=
      Finset.measurable_fun_prod _ fun i _ ↦ (hFi i).comp (measurable_pi_apply i)
    change (∫⁻ z : P, (∏ i, F (x (I i)) (z i)) * ENNReal.ofReal (‖f x‖ ^ 2) ∂ν) = _
    rw [lintegral_mul_const _ hPi,
      lintegral_configuration_prod b k (fun i ↦ F (x (I i))) hFi]
    simp_rw [show ∀ x, (∫⁻ z, F x z) = ENNReal.ofReal (Real.sqrt (ψ x)) from
      lintegral_coldLocalizedHeatFeature_row b.side hh ψ]
  refine ⟨fun z ↦ n * (∫⁻ x : X, W (z, x) ∂μ), hRows.const_mul n,
    fun z ↦ boundedNormalHeat_smearedNorm_le_weightedPosition b m k v hh hψ hψB g hg z j, ?_⟩
  calc
    _ = n * ∫⁻ x : X, ∫⁻ z : P, W (z, x) ∂ν ∂μ := by
      rw [lintegral_const_mul _ hRows, lintegral_lintegral_swap hW.aemeasurable]
    _ = _ := by
      simp_rw [hRow]
      exact (lintegral_coldOrderedPositionWeight B (Real.continuous_sqrt.measurable.comp hψ)
        (fun _ ↦ Real.sqrt_nonneg _) f hfB I).symm

/-- The normal endpoint in the affine arc moment, with its Gibbs
partition denominator. -/
def boundedColdSmearedProductNormalMoment (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    (T : Temperature) (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let B := b.withParticles (m + k)
  let D := boundedColdSmearedAnnihilationProduct b m k g
  (∑' j, boltzmannWeight (boundedEigenenergy B v) T j * ‖D (boundedEigenbasis B v j)‖ ^ 2) /
    partitionFunction (boundedEigenenergy B v) T

set_option maxHeartbeats 1800000 in
private theorem exists_boundedSingletonNormalHeat_measurable_bound
    (b : Box) (m : ℕ) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.bounded v) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let B := b.withParticles (m + 1)
    ∃ H : Configuration (b.withParticles 1) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (boundedColdSmearedProductNormalMoment b m 1 v T (fun i ↦ g (z i))) ≤ H z) ∧
      (∫⁻ z, H z) = ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x)) X)
        ∂canonicalCutLaw B (.bounded v) T := by
  intro B
  let P := Configuration (b.withParticles 1)
  let E := BoundedEigenIndex B v
  let : Countable E := countable_boundedEigenIndex B v
  let W := boltzmannWeight (boundedEigenenergy B v) T
  let Z := ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T)
  let G := coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x))
  choose U hUm hUb hUeq using fun j : E ↦ exists_boundedNormalHeat_smearedNorm_measurable_bound b m 1 v hh hψ hψB g hg j
  have hU (j : E) : Measurable (fun z : P ↦ ENNReal.ofReal (W j) * U j z) := (hUm j).const_mul _
  have hSum : Measurable (fun z : P ↦ ∑' j : E, ENNReal.ofReal (W j) * U j z) := Measurable.tsum hU
  refine ⟨fun z ↦ Z⁻¹ * (∑' j : E, ENNReal.ofReal (W j) * U j z), hSum.const_mul _, ?_, ?_⟩
  · intro z
    let N (j : E) := ‖boundedColdSmearedAnnihilationProduct b m 1
      (fun i ↦ g (z i)) (boundedEigenbasis B v j)‖ ^ 2
    change ENNReal.ofReal ((∑' j : E, W j * N j) / interactionPartitionFunction B (.bounded v) T) ≤ _
    refine (ofReal_tsum_div_le hZ (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
      (fun j ↦ sq_nonneg _)).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hUb j z))
  · have hG : Measurable G :=
      measurable_coldOrderedPositionWeight B 1 (Real.continuous_sqrt.measurable.comp hψ)
    have hDiag := canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace B v T hZ hG
    have hEq : (∑' j : E, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z)) =
        Z * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw B (.bounded v) T) :=
      (tsum_congr fun j ↦ congrArg (ENNReal.ofReal (W j) * ·) (hUeq j)).trans hDiag.symm
    rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hU j).aemeasurable)]
    change Z⁻¹ * (∑' j : E, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) = _
    rw [show (∑' j : E, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) =
        ∑' j : E, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z) from
      tsum_congr fun j ↦ lintegral_const_mul _ (hUm j)]
    rw [hEq, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem exists_boundedSingletonAntiHeat_smearedNorm_measurable_bound
    (b : Box) (m : ℕ) (v : BoundedRepulsion)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (j : BoundedEigenIndex (b.withParticles m) v) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D (z : Torus b.side) : BosonicL2 B →L[ℂ] BosonicL2 A :=
      boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g z)
    let f := (boundedEigenbasis A v j).val
    ∃ U : Torus b.side → ℝ≥0∞, Measurable U ∧
      (∀ z, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B)
        (F := BosonicL2 A) (D z)) (boundedEigenbasis A v j)‖ ^ 2) ≤ U z) ∧
      (∫⁻ z, U z) = freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
        ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X) * ENNReal.ofReal (‖f X‖ ^ 2) := by
  intro A B D f
  let X := Configuration A
  let Y := Torus b.side
  let μ : Measure X := volume
  let ν : Measure Y := volume
  let e := boundedEigenbasis A v j
  obtain ⟨N, F, hN, hF, hFB, hFEq, hSym⟩ := exists_bounded_pointwiseSymmetric_softEigenbasis A v j
  let G (x z : Y) := coldLocalizedHeatFeature b.side h ψ x z
  have hG : Measurable (Function.uncurry G) := measurable_coldHeatFeature b.side h hψ
  have hGz (z : Y) : Measurable (fun x : Y ↦ G x z) :=
    hG.comp (measurable_id.prodMk measurable_const)
  have hG₀ (x z : Y) : 0 ≤ G x z := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hGB (x z : Y) : G x z ≤ C.toReal := by
    have hR : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hR).trans (ENNReal.toReal_mono hC (hHeat x z))
  let R (p : Y × Y) := ENNReal.ofReal (G p.1 p.2 ^ 2)
  let S (i : Fin m) (p : X × Y) := ENNReal.ofReal (G (p.1 i) p.2) * ENNReal.ofReal (‖F p.1‖ ^ 2)
  let U (z : Y) := (∫⁻ x : Y, R (x, z) ∂ν) + ∑ i : Fin m, ∫⁻ x : X, S i (x, z) ∂μ
  have hR : Measurable R := (hG.pow_const 2).ennreal_ofReal
  have hS (i : Fin m) : Measurable (S i) :=
    (hG.ennreal_ofReal.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).mul
      ((hF.norm.pow_const 2).ennreal_ofReal.comp measurable_fst)
  have hUR : Measurable (fun z : Y ↦ ∫⁻ x : Y, R (x, z) ∂ν) := hR.lintegral_prod_left'
  have hUS (i : Fin m) : Measurable (fun z : Y ↦ ∫⁻ x : X, S i (x, z) ∂μ) := (hS i).lintegral_prod_left'
  have hU : Measurable U := hUR.add (Finset.measurable_fun_sum _ fun i _ ↦ hUS i)
  have hNorm : (∫ Y : X, ‖F Y‖ ^ 2 ∂μ) = 1 := by
    have he : ‖f‖ = 1 := (boundedEigenbasis A v).orthonormal.norm_eq_one j
    have hSq : (fun x : X ↦ ‖f x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖F x‖ ^ 2 :=
      hFEq.mono fun _ hx ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hx
    rw [← integral_congr_ae hSq, ← OAI.IndicatorStrong.norm_sq_integral f, he, one_pow]
  have hInt (z : Y) : Integrable (fun x : Y ↦ G x z) ν := by
    apply (integrable_const C.toReal).mono' (hGz z).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hG₀ x z)]; exact hGB x z
  have hInt2 (z : Y) : Integrable (fun x : Y ↦ G x z ^ 2) ν := by
    apply (integrable_const (C.toReal ^ 2)).mono' ((hGz z).pow_const 2).aestronglyMeasurable
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hG₀ x z) (hGB x z) 2
  have hSInt (i : Fin m) (z : Y) : Integrable (fun X : X ↦ G (X i) z * ‖F X‖ ^ 2) μ := by
    apply (integrable_const (C.toReal * N ^ 2)).mono'
      (((hGz z).comp (measurable_pi_apply i)).mul (hF.norm.pow_const 2)).aestronglyMeasurable
    refine Eventually.of_forall fun x ↦ ?_
    change ‖G (x i) z * ‖F x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hG₀ (x i) z) (sq_nonneg _))]
    exact mul_le_mul (hGB (x i) z) (pow_le_pow_left₀ (norm_nonneg _) (hFB x) 2)
      (sq_nonneg _) ENNReal.toReal_nonneg
  refine ⟨U, hU, ?_, ?_⟩
  · intro z
    have hBound := boundedSingletonCreation_adjoint_norm_sq_le_ring_add_strings b m v (g z) (hGz z)
      (fun x ↦ hG₀ x z) ENNReal.toReal_nonneg (fun x ↦ hGB x z) (hg z) e F hF hN hFB hFEq hSym
    refine (ENNReal.ofReal_le_ofReal hBound).trans ?_
    have hGInt₀ : 0 ≤ ∫ x : Y, G x z ∂ν := integral_nonneg fun x ↦ hG₀ x z
    have hSInt₀ (i : Fin m) : 0 ≤ ∫ X : X, G (X i) z * ‖F X‖ ^ 2 ∂μ :=
      integral_nonneg fun X ↦ mul_nonneg (hG₀ (X i) z) (sq_nonneg _)
    have hCol : ENNReal.ofReal (∫ x : Y, G x z ∂ν) ≤ 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hInt z) (Eventually.of_forall fun x ↦ hG₀ x z)]
      exact lintegral_coldLocalizedHeatFeature_col_le_one b.side hh hψB z
    change ENNReal.ofReal ((∫ x : Y, G x z ^ 2 ∂ν) * (∫ X : X, ‖F X‖ ^ 2 ∂μ) +
      ∑ i : Fin m, (∫ x : Y, G x z ∂ν) * (∫ X : X, G (X i) z * ‖F X‖ ^ 2 ∂μ)) ≤ U z
    rw [hNorm, mul_one, ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _) (Finset.sum_nonneg
      fun i _ ↦ mul_nonneg hGInt₀ (hSInt₀ i)), ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ mul_nonneg hGInt₀ (hSInt₀ i)),
      ofReal_integral_eq_lintegral_ofReal (hInt2 z) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul hGInt₀, ofReal_integral_eq_lintegral_ofReal (hSInt i z)
      (Eventually.of_forall fun X ↦ mul_nonneg (hG₀ (X i) z) (sq_nonneg _))]
    have hProd (X : X) : ENNReal.ofReal (G (X i) z * ‖F X‖ ^ 2) = S i (X, z) :=
      ENNReal.ofReal_mul (hG₀ (X i) z)
    simp_rw [hProd]
    exact mul_le_of_le_one_left' hCol
  · change (∫⁻ z : Y, (∫⁻ x : Y, R (x, z) ∂ν) + ∑ i : Fin m, (∫⁻ x : X, S i (x, z) ∂μ) ∂ν) = _
    rw [lintegral_add_left hUR, lintegral_finsetSum _ (fun i _ ↦ hUS i), ← lintegral_prod_symm' R hR]
    rw [show (∫⁻ p : Y × Y, R p ∂ν.prod ν) =
        freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) from
      lintegral_coldLocalizedHeatFeature_sq b.side hh hψ hψ₀]
    apply congrArg ((freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x))) + ·)
    have hRow (i : Fin m) : (∫⁻ z : Y, ∫⁻ x : X, S i (x, z) ∂μ ∂ν) =
        ∫⁻ x : X, ENNReal.ofReal (Real.sqrt (ψ (x i))) * ENNReal.ofReal (‖F x‖ ^ 2) ∂μ := by
      rw [← lintegral_prod_symm' _ (hS i), lintegral_prod _ (hS i).aemeasurable]
      apply lintegral_congr
      intro x
      have hZ : Measurable (fun z : Y ↦ ENNReal.ofReal (G (x i) z)) :=
        hG.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ z : Y, ENNReal.ofReal (G (x i) z) * ENNReal.ofReal (‖F x‖ ^ 2) ∂ν) = _
      rw [lintegral_mul_const _ hZ, lintegral_coldLocalizedHeatFeature_row b.side hh ψ]
    simp_rw [hRow]
    have hMeasSub (i : Fin m) : Measurable (fun x : X ↦
        ENNReal.ofReal (Real.sqrt (ψ (x i))) * ENNReal.ofReal (‖F x‖ ^ 2)) :=
      (((Real.continuous_sqrt.measurable.comp hψ).comp (measurable_pi_apply i)).ennreal_ofReal).mul
        (hF.norm.pow_const 2).ennreal_ofReal
    rw [← lintegral_finsetSum _ (fun i _ ↦ hMeasSub i)]
    apply lintegral_congr_ae
    filter_upwards [hFEq] with x hx
    change f x = F x at hx
    rw [hx, cutFieldSum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _), Finset.sum_mul]

/-- The anti-normal endpoint in the affine arc moment, normalized by the bath partition. -/
def boundedColdSmearedProductAntiNormalMoment (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    (T : Temperature) (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let D : BosonicL2 B →L[ℂ] BosonicL2 A :=
    boundedColdSmearedAnnihilationProduct b m k g
  let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B) (F := BosonicL2 A) D
  (∑' j, boltzmannWeight (boundedEigenenergy A v) T j * ‖D' (boundedEigenbasis A v j)‖ ^ 2) /
    partitionFunction (boundedEigenenergy A v) T

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- After integration of its physical heat column, the singleton
anti-normal Gibbs contribution is bounded by the heat return mass and
the bath cut expectation of the row profile, normalized in the bath sector. -/
theorem exists_boundedColdSmearedProductAntiNormalMoment_singleton_measurable_bound
    (b : Box) (m : ℕ) (v : BoundedRepulsion) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.bounded v) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let A := b.withParticles m
    ∃ H : Torus b.side → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (boundedColdSmearedProductAntiNormalMoment b m 1 v T (fun _ ↦ g z)) ≤ H z) ∧
      (∫⁻ z, H z) = (freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
          ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw A (.bounded v) T) := by
  intro A
  let B := b.withParticles (m + 1)
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let Y := Torus b.side
  let E := BoundedEigenIndex A v
  let : Countable E := countable_boundedEigenIndex A v
  let D (z : Y) : BosonicL2 B →L[ℂ] BosonicL2 A :=
    boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g z)
  let N (z : Y) (j : E) := ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B)
    (F := BosonicL2 A) (D z)) (boundedEigenbasis A v j)‖ ^ 2
  let W := boltzmannWeight (boundedEigenenergy A v) T
  let Z_A := ENNReal.ofReal (interactionPartitionFunction A (.bounded v) T)
  let R := freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x))
  let G := cutFieldSum A (fun x ↦ Real.sqrt (ψ x))
  let Q (j : E) := ∫⁻ X, ENNReal.ofReal (G X) * ENNReal.ofReal (‖(boundedEigenbasis A v j).val X‖ ^ 2)
  choose U hUm hUb hUeq using fun j : E ↦
    exists_boundedSingletonAntiHeat_smearedNorm_measurable_bound b m v hh hψ hψ₀ hψB g hg j
  have hU (j : E) : Measurable (fun z : Y ↦ ENNReal.ofReal (W j) * U j z) := (hUm j).const_mul _
  have hSum : Measurable (fun z : Y ↦ ∑' j : E, ENNReal.ofReal (W j) * U j z) := Measurable.tsum hU
  have hW (j : E) : 0 ≤ W j := (boltzmannWeight_pos (boundedEigenenergy A v) T j).le
  have hPart : (∑' j : E, ENNReal.ofReal (W j)) = Z_A :=
    (ENNReal.ofReal_tsum_of_nonneg hW (boundedBoltzmannTrace A v T).1).symm
  have hG : Measurable G := Finset.measurable_fun_sum _ fun i _ ↦
    (Real.continuous_sqrt.measurable.comp hψ).comp (measurable_pi_apply i)
  have hDiag := canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace A v T hZA hG
  refine ⟨fun z ↦ Z_A⁻¹ * (∑' j : E, ENNReal.ofReal (W j) * U j z), hSum.const_mul _, ?_, ?_⟩
  · intro z
    change ENNReal.ofReal ((∑' j : E, W j * N z j) / interactionPartitionFunction A (.bounded v) T) ≤ _
    refine (ofReal_tsum_div_le hZA hW (fun j ↦ sq_nonneg _)).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hUb j z))
  · calc
      _ = Z_A⁻¹ * (∑' j : E, ENNReal.ofReal (W j) * (R + Q j)) := by
        rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hU j).aemeasurable)]
        apply congrArg (Z_A⁻¹ * ·)
        exact tsum_congr fun j ↦ (lintegral_const_mul _ (hUm j)).trans
          (congrArg (ENNReal.ofReal (W j) * ·) (hUeq j))
      _ = _ := by
        have hQS : (∑' j : E, ENNReal.ofReal (W j) * Q j) =
            Z_A * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw A (.bounded v) T) := hDiag.symm
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hPart, hQS, ← mul_add, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZA).ne' ENNReal.ofReal_ne_top, one_mul]



set_option maxHeartbeats 2600000 in
/-- Partition-normalized strip interpolation for the actual marked
singleton bridge. The partition ratio is raised to the short time fraction,
and the cut moments use the probability laws of their own sectors. -/
theorem lintegral_canonicalBoundedMarkedColdUnorderedWeight_singleton_le_partitionNormalizedCuts
    (b : Box) (v : BoundedRepulsion) (T : Temperature) (m : ℕ) (α : Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.bounded v) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.bounded v) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let θ := s / T.val⁻¹
    let Z_A := interactionPartitionFunction A (.bounded v) T
    let Z_B := interactionPartitionFunction B (.bounded v) T
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard 1,
      ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B (.bounded v) T α) ≤ q * ENNReal.ofReal ((Z_A / Z_B) ^ θ) *
      (ENNReal.ofReal (1 - θ) *
        (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw B (.bounded v) T) +
      ENNReal.ofReal θ * (freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
        ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw A (.bounded v) T)) := by
  intro A B θ Z_A Z_B
  let X := LabelledEndpoints (b.withParticles 1)
  let Y := Configuration (b.withParticles 1)
  let μ := EndpointVolume (b.withParticles 1)
  let K := canonicalSubperiodRemovedArcKernel b m 1 (.bounded v) s (T.val⁻¹ - s)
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
  obtain ⟨N, hNm, hNb, hNe⟩ := exists_boundedSingletonNormalHeat_measurable_bound b m v T hZB hh hψ hψB g hg
  obtain ⟨H, hHm, hHb, hHe⟩ :=
    exists_boundedColdSmearedProductAntiNormalMoment_singleton_measurable_bound b m v T hZA hh hψ hψ₀ hψB g hg
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hsβ : s < T.val⁻¹ := hShort.trans (half_lt_self hβ)
  have hθ : 0 ≤ θ := div_nonneg hs.le hβ.le
  have hθ₁ : θ ≤ 1 := (div_le_one₀ hβ).mpr hsβ.le
  let zRatio := Z_A / Z_B
  have hzRatio : 0 < zRatio := div_pos hZA hZB
  let V (p : Y × X) := K p.2 * ENNReal.ofReal (F (p.1 0) (p.2.1 0) * F (p.1 0) (p.2.2 0))
  have hVL : Measurable (fun p : Y × X ↦ (p.1 0, p.2.1 0)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd.fst)
  have hVR : Measurable (fun p : Y × X ↦ (p.1 0, p.2.2 0)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)
  have hV : Measurable V := ((measurable_canonicalSubperiodRemovedArcKernel b m 1 (.bounded v) s _).comp measurable_snd).mul
    ((hF.comp hVL).mul (hF.comp hVR)).ennreal_ofReal
  let n := ((m + 1).descFactorial 1 : ℝ≥0∞)
  let zB := (ENNReal.ofReal Z_B)⁻¹
  let phase := ENNReal.ofReal (zRatio ^ θ)
  have hSection (z : Y) : (n * zB) * (∫⁻ p, V (z, p) ∂μ) ≤ phase *
      (ENNReal.ofReal (1 - θ) * N z + ENNReal.ofReal θ * H (z 0)) := by
    let L := (boundedColdRemovedArcSmearedProductIntegral b m 1 v s (T.val⁻¹ - s) (fun i ↦ Fc (z i))).re
    have hL : (∫⁻ p, V (z, p) ∂μ) = ENNReal.ofReal L := by
      simpa only [V, Fin.prod_univ_one, L, K] using
        lintegral_boundedColdRemovedArcKernel_realRankOneProduct b m 1 v hs (sub_pos.mpr hsβ)
          (fun i ↦ hFz (z i)) (fun i ↦ hF₀ (z i)) ENNReal.toReal_nonneg (fun i ↦ hFB (z i))
    rw [hL, show (n * zB) * ENNReal.ofReal L = ENNReal.ofReal (((m + 1).descFactorial 1 : ℝ) * L / Z_B) by
      rw [ENNReal.ofReal_div_of_pos hZB, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      dsimp only [n, zB]
      rw [div_eq_mul_inv]
      ac_rfl]
    let G (i : Fin 1) := g (z i)
    let normal := boundedColdSmearedProductNormalMoment b m 1 v T G
    let anti := boundedColdSmearedProductAntiNormalMoment b m 1 v T G
    have hStrip : ((m + 1).descFactorial 1 : ℝ) * L / Z_B ≤
        zRatio ^ θ * ((1 - θ) * normal + θ * anti) :=
      boundedColdRemovedArcSmearedProductIntegral_le_partition_interpolation b m 1 v T hs hsβ G
        (fun i ↦ Fc (z i)) (fun i ↦ hFcz (z i)) ENNReal.toReal_nonneg (fun i ↦ hFcB (z i))
        (fun i ↦ hg (z i)) hZA hZB
    have hAnti : ENNReal.ofReal anti ≤ H (z 0) := by
      have hG : G = (fun _ ↦ g (z 0)) := funext fun i ↦ congrArg (fun j ↦ g (z j)) (Subsingleton.elim i 0)
      simpa only [anti, hG] using hHb (z 0)
    refine (ENNReal.ofReal_le_ofReal hStrip).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hzRatio.le _)]
    apply mul_le_mul' le_rfl
    exact ofReal_weighted_add_le hθ hθ₁ (hNb z) hAnti
  refine (lintegral_canonicalMarkedSubperiodUnorderedWeight_le_localizedHeatFeature b m 1 (.bounded v) T α s hs hShort
    hw q hh hψ hU).trans ?_
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul, Fin.prod_univ_one]
  have hIntV : Measurable (fun z : Y ↦ ∫⁻ p, V (z, p) ∂μ) := hV.lintegral_prod_right'
  have hEval := measurePreserving_singletonConfiguration_apply b
  have hHmz : Measurable (fun z : Y ↦ H (z 0)) := hHm.comp hEval.measurable
  change (q * (n * zB)) * (∫⁻ z, ∫⁻ p, V (z, p) ∂μ) ≤ _
  rw [mul_assoc, ← lintegral_const_mul _ hIntV]
  refine (mul_le_mul' le_rfl (lintegral_mono hSection)).trans_eq ?_
  have hSum : Measurable (fun z : Y ↦ ENNReal.ofReal (1 - θ) * N z +
      ENNReal.ofReal θ * H (z 0)) :=
    (hNm.const_mul _).add (hHmz.const_mul _)
  rw [lintegral_const_mul phase hSum,
    lintegral_add_left (hNm.const_mul _), lintegral_const_mul _ hNm,
    lintegral_const_mul _ hHmz, hEval.lintegral_comp hHm, hNe, hHe, mul_assoc]

set_option maxHeartbeats 1900000 in
/-- A finite-volume cold terminal diameter bound with its explicit
Gaussian, partition, localization and heat-return factors. -/
theorem exists_canonicalBoundedSubperiodTerminalTrimmedDiameterCost_le_gaussian :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (b : Box) (wPot : BoundedRepulsion) (T : Temperature),
      0 < b.particles → ∀ {l r : ℝ}, 0 < l → ∀ hr : 0 < r, l + r = T.val⁻¹ / 2 →
      ∀ {R w : ℝ}, let D := subperiodTerminalTrimDiameter R w
      0 ≤ D → D < b.side.val / 2 → ∀ {Q : Set (Torus b.side)}, MeasurableSet Q →
      ∀ V : ℝ, V = (volume : Measure (Torus b.side)).real Q → 0 < V →
      ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ Q → d x ≤ torusDistance b.side x y) →
      ∀ {P heat mass density : ℝ}, 0 ≤ P → 0 ≤ heat → 0 ≤ mass →
      (b.particles : ℝ) / b.side.val ^ 3 ≤ density →
      let v := Interaction.bounded wPot
      let A := b.withParticles (b.particles - 1)
      0 < interactionPartitionFunction A v T → 0 < interactionPartitionFunction b v T →
      Real.exp (r * (canonicalFreeEnergy b v T - canonicalFreeEnergy A v T)) ≤ P →
      freeTorusHeatKernel b.side (r + r) 0 0 ≤ ENNReal.ofReal heat →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(c / 8) * d x ^ 2 / r))) ≤ ENNReal.ofReal mass →
      canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w Q ≤
        2 * (C * Real.exp (-c * D ^ 2 / r) * P * ((density + heat) * mass) / V) := by
  obtain ⟨c, C, hc, hC, hKernel⟩ := exists_bridgeEndpointKernel_coldOutwardDiameter_le
  refine ⟨c, C.toReal, hc, ENNReal.toReal_nonneg, ?_⟩
  rintro ⟨n, L⟩ wPot T hN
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
  have hTest := lintegral_canonicalBoundedMarkedColdUnorderedWeight_singleton_le_partitionNormalizedCuts b wPot T m α hr hShort
    (measurable_const.indicator (measurableSet_coldOutwardDiameterTest b hQ D)) q hr hψ
    (fun _ ↦ Real.exp_nonneg _) hψ₁ hQk hZA hZB
  change (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard 1,
    ∏ i ∈ J, (coldOutwardDiameterTest b Q D).indicator (1 : ConfigurationPath 1 b.side → ℝ≥0∞)
      (MarkedSegment.singleSegment (canonicalMarkedColdArm b T r hr hShort false p) i)
      ∂canonicalMarkedLoopMeasure b v T α) ≤ _ at hTest
  rw [← lintegral_nativeColdDiameterCount_eq_markedSingleton b v T α hr hShort hQ D] at hTest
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
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) ≤ ENNReal.ofReal M := by
    refine hTest.trans ((mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPartition))
      (add_le_add (mul_le_mul' le_rfl hFullCut) (mul_le_mul' le_rfl hBathCut))).trans_eq ?_)
    rw [hWeighted]
    dsimp only [q, U, M]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal * Real.exp (-c * D ^ 2 / r) * P),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal * Real.exp (-c * D ^ 2 / r)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
  apply canonicalSubperiodTerminalTrimmedDiameterCost_le_of_nativeColdDiameterBudget b v T hl hr ht hD hSide hQ
    (hV ▸ hVol) (div_nonneg hM hVol.le)
  rw [← hV, mul_comm V, div_mul_cancel₀ _ hVol.ne']
  exact hCount

set_option maxHeartbeats 2200000 in
/-- The terminal diameter cost is uniformly small on the physical mesh
subdivisions when the short time fraction parameter tends to zero. -/
theorem exists_canonicalBoundedSubperiodTerminalTrimmedDiameterCost_le_on_mesh
    {ε : ℝ} (hε : 0 < ε) :
    ∃ threshold > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) threshold,
      ∀ (b : Box) (wPot : BoundedRepulsion) (T : Temperature) {m n : ℕ},
      0 < m → 0 < n → 0 < b.particles → (b.particles : ℝ) / b.side.val ^ 3 ≤ 2 →
      let v := Interaction.bounded wPot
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
  obtain ⟨c, C, hc, hC, hCost⟩ := exists_canonicalBoundedSubperiodTerminalTrimmedDiameterCost_le_gaussian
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
  intro t₀ ht b wPot T m n hm hn hN hDensity v A hZA hZB R r l w width hR₁ hl hSupport hWidthLo hWidthHi site cell hr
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
  have hBound := hCost b wPot T hN hl hr hClock hD hDside hQ V rfl hV₀ d hd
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


set_option maxHeartbeats 1600000 in
/-- The bounded-repulsion diameter component of the cold subperiod path bounds
holds on every actual rounded mesh in the stated order of limits. -/
theorem eventually_canonicalBoundedSubperiodTerminalTrimmedDiameterCost_cold_on_roundedMeshes
    (wPot : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ε : ℝ} (hε : 0 < ε) (coarseMultiplier : ℝ := 4) :
    ∃ threshold > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) threshold,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let v := Interaction.bounded wPot
        let b := scaledBox (hρ i) box
        let f := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength v (hρ i)
        ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
          let m := mesh.siteCount
          let R := torusMeshWidth b.side m
          let r := t₀ * R ^ 2
          let l := τ.val⁻¹ / 2 - r
          ∀ hr : 0 < r, ∀ {n : ℕ}, 0 < n →
            let w := t₀ ^ (1 / 4 : ℝ)
            let width := torusTerminalCubeWidth b.side m n w
            (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 → 2 * width ≤ t₀ ^ 2 * R →
            ∀ (site : Child m) (cell : Child n), canonicalSubperiodTerminalTrimmedDiameterCost
              b f τ l hr R w (torusTerminalCube b.side site w cell) ≤ ε := by
  let v := Interaction.bounded wPot
  let f (i : ℕ) := v.densityDilation (hρ i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let u (i : ℕ) := (f i).scatteringLength
  let w' (i : ℕ) := wPot.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hf (i : ℕ) : f i = Interaction.bounded (w' i) := rfl
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, f, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hβ : Tendsto (fun i ↦ (τ i).val⁻¹) atTop atTop :=
    tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    (le_refl (0 : ℝ)) zero_lt_one hCold
  obtain ⟨threshold, hThreshold, hMesh⟩ := exists_canonicalBoundedSubperiodTerminalTrimmedDiameterCost_le_on_mesh hε
  refine ⟨threshold, hThreshold, fun t₀ ht ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with nominal hNominal
  let RMax := (base : ℝ) * nominal
  let rMax := t₀ * RMax ^ 2
  have hRMax : 0 < RMax := mul_pos (Nat.cast_pos.mpr hBase) (zero_lt_one.trans hNominal)
  have hRate : Tendsto (fun i ↦ rMax * (108 / rescaledKineticCoefficient * u i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hu.const_mul (108 / rescaledKineticCoefficient)).const_mul rMax
  filter_upwards [hFree, hβ.eventually_gt_atTop (2 * rMax), hRate.eventually_lt_const zero_lt_one]
    with i hi hβi hRatei
  have hBoxDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hi, hBoxDensity, eventually_particles_pos (hρ i)] with box hSupport hDensity hN
  intro v' b f' τ' K mesh m R r l hr n hn w width hWidthLo hWidthHi site cell
  have hN' : 0 < b.particles := hN
  have hRWidth : R ∈ Ico nominal RMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal RMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR₁ : 1 ≤ R := hNominal.le.trans hRWidth.1
  have hR : 0 ≤ R := zero_le_one.trans hR₁
  have hrBound : r ≤ rMax := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRWidth.2.le 2) ht.1.le
  have hl : 0 < l := by
    change 0 < (τ i).val⁻¹ / 2 - r
    linarith only [hβi, hrBound]
  let A := b.withParticles (b.particles - 1)
  have hZA := boundedPartitionFunction_pos A (w' i) (τ i)
  have hZB := boundedPartitionFunction_pos b (w' i) (τ i)
  have hF := hSupport 1 hN'
  have hF' : canonicalFreeEnergy b (f i) (τ i) - canonicalFreeEnergy A (f i) (τ i) ≤
      108 / rescaledKineticCoefficient * u i := by
    simp only [Nat.cast_one, mul_one] at hF
    change canonicalFreeEnergy b (f i) (τ i) - 108 / rescaledKineticCoefficient * u i ≤
      canonicalFreeEnergy A (f i) (τ i) at hF
    linarith only [hF]
  have hSlope₀ : 0 ≤ 108 / rescaledKineticCoefficient * u i :=
    mul_nonneg (div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le) (Interaction.scatteringLength_pos (f i)).le
  have hFin : r * (canonicalFreeEnergy b (f i) (τ i) - canonicalFreeEnergy A (f i) (τ i)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hF' hr.le).trans ((mul_le_mul_of_nonneg_right hrBound hSlope₀).trans hRatei.le)
  rw [hf] at hFin
  change canonicalSubperiodTerminalTrimmedDiameterCost b (f i) (τ i) l hr R w
    (torusTerminalCube b.side site w cell) ≤ ε
  rw [hf]
  exact hMesh t₀ ht b (w' i) (τ i) (mesh.siteCount_pos hBase) hn hN' hDensity.le hZA hZB hR₁ hl
    hFin hWidthLo hWidthHi site cell hr

end
end BoseEinstein
