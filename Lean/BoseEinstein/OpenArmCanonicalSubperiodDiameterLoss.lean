import BoseEinstein.OpenArmLiftedDiameterTail
import BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
import BoseEinstein.OpenArmCanonicalSubperiodEndpointFactors

/-! # Physical weighted bounds for the actual subperiod diameter loss -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere
open scoped ENNReal Classical

open private subperiodOuterHeat_eq_product from BoseEinstein.OpenArmCanonicalSubperiodEndpointFactors
open private measurable_canonicalSubperiodDiameterLoss from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction)

local notation "I" => Fin b.particles
local notation "J" => I × Fin 2
local notation "P" => Equiv.Perm I
local notation "X" => Torus b.side
local notation "Lift" => CanonicalSubperiodArmArray b

private def subperiodDiameterEvent (r R : ℝ) (Q : Set X) (j : J) : Set Lift :=
  {p | p.1.1.2 j.1 ∈ Q ∧ (p.2 j).2 ∈ openArmPinnedDiameterFail r R}

private theorem measurableSet_subperiodDiameterEvent (r R : ℝ) {Q : Set X} (hQ : MeasurableSet Q) (j : J) :
    MeasurableSet (subperiodDiameterEvent b r R Q j) := by
  exact (((measurable_pi_apply j.1).comp measurable_fst.fst.snd) hQ).inter
    ((measurableSet_openArmPinnedDiameterFail r R).preimage
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))

private def subperiodExteriorInteraction (l : ℝ) (z : SubperiodOuterRecord b) : ℝ≥0∞ :=
  interactionPathWeight b v l (subperiodOuterExterior b z 0) *
    interactionPathWeight b v l (subperiodOuterExterior b z 1)

/-- Broaden exactly one arm heat to duration `2r`, leaving the exterior
bridges, their physical interaction, and the other arm heat factors. -/
def canonicalSubperiodBroadenedArmMass (l r : ℝ) (τ σ : P) (Q : Set X) (j : J) : ℝ≥0∞ :=
  ∫⁻ z : SubperiodOuterRecord b in {z | z.1.2 j.1 ∈ Q},
    subperiodExteriorInteraction b v l z *
      (bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.1.1) *
        bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.2.1)) *
      (∏ k ∈ Finset.univ.erase j, canonicalSubperiodArmHeat b r τ σ (z.1.1, z.2) k (z.1.2 k.1)) *
        canonicalSubperiodArmHeat b (2 * r) τ σ (z.1.1, z.2) j (z.1.2 j.1) ∂subperiodOuterRecordLaw b l

set_option maxHeartbeats 1000000 in
private theorem canonicalSubperiodLiftedBranch_diameterEvent_le {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : P) {Q : Set X} (hQ : MeasurableSet Q) (j : J) {R : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hTail : ∀ e : LabelledEndpoints ⟨1, b.side⟩,
      freeTorusHeatKernel b.side r (e.1 0) (e.2 0) * openArmLiftedPinnedKernel b.side hr e (openArmPinnedDiameterFail r R) ≤
        C * freeTorusHeatKernel b.side (2 * r) (e.1 0) (e.2 0)) :
    canonicalSubperiodLiftedBranchMeasure b v l hr τ σ (subperiodDiameterEvent b r R Q j) ≤
      C * canonicalSubperiodBroadenedArmMass b v l r τ σ Q j := by
  let ν := subperiodOuterRecordLaw b l
  let K := openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)
  let E := subperiodDiameterEvent b r R Q j
  let A : Set (SubperiodOuterRecord b) := {z | z.1.2 j.1 ∈ Q}
  let B : Set (J → CanonicalSubperiodLift b) := {a | (a j).2 ∈ openArmPinnedDiameterFail r R}
  let H := subperiodOuterHeat b l r τ σ
  let W := subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
    (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
    (subperiodOuterExterior b) v l r
  let W₀ := subperiodExteriorInteraction b v l
  let majorant (p : Lift) := A.indicator (H * W₀) p.1 * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2
  have : IsFiniteMeasure ν := subperiodOuterRecordLaw_isFinite b hl
  have : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)))
  have hA : MeasurableSet A := ((measurable_pi_apply j.1).comp measurable_fst.snd) hQ
  have hB : MeasurableSet B := (measurableSet_openArmPinnedDiameterFail r R).preimage
    (measurable_snd.comp (measurable_pi_apply j))
  have hW₀ : Measurable W₀ := ((measurable_interactionPathWeight b v l).comp
    ((measurable_pi_apply 0).comp (measurable_subperiodOuterExterior b))).mul
    ((measurable_interactionPathWeight b v l).comp ((measurable_pi_apply 1).comp (measurable_subperiodOuterExterior b)))
  have hMaj : Measurable majorant := (((measurable_subperiodOuterHeat b l r τ σ).mul hW₀).indicator hA
    |>.comp measurable_fst).mul ((measurable_const.indicator hB).comp measurable_snd)
  have hPoint (p : Lift) : W p ≤ W₀ p.1 := by
    unfold W subperiodFreezeWeight W₀ subperiodExteriorInteraction
    conv_rhs => rw [← mul_one (interactionPathWeight b v l (subperiodOuterExterior b p.1 0) *
      interactionPathWeight b v l (subperiodOuterExterior b p.1 1))]
    exact mul_le_mul' le_rfl ((mul_le_mul' (interactionPathWeight_le_one b v hr.le _)
      (interactionPathWeight_le_one b v hr.le _)).trans_eq (one_mul _))
  have hEv (z : SubperiodOuterRecord b) : K z B =
      openArmLiftedPinnedKernel b.side hr (subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j z)
        (openArmPinnedDiameterFail r R) := by
    let U : Set (CanonicalSubperiodLift b) := Prod.snd ⁻¹' openArmPinnedDiameterFail r R
    have hU : MeasurableSet U := (measurableSet_openArmPinnedDiameterFail r R).preimage measurable_snd
    change Measure.pi (fun k ↦ canonicalSubperiodLiftKernel b hr τ σ k z) ((fun a ↦ a j) ⁻¹' U) = _
    rw [← Measure.map_apply (measurable_pi_apply j) hU,
      (measurePreserving_eval (fun k ↦ canonicalSubperiodLiftKernel b hr τ σ k z) j).map_eq,
      canonicalSubperiodLiftKernel, Kernel.comap_apply, openArmTaggedLiftedPinnedKernel, Kernel.map_apply _
        measurable_prodMk_left, Measure.map_apply measurable_prodMk_left hU]
    rfl
  calc
    _ = ∫⁻ p, E.indicator (fun p ↦ H p.1 * W p) p ∂ν ⊗ₘ K := by
      change ((ν ⊗ₘ K).withDensity (fun p ↦ H p.1 * W p)) E = _
      rw [withDensity_apply _ (measurableSet_subperiodDiameterEvent b r R hQ j),
        ← lintegral_indicator (measurableSet_subperiodDiameterEvent b r R hQ j)]
    _ ≤ ∫⁻ p, majorant p ∂ν ⊗ₘ K := by
      apply lintegral_mono
      intro p
      by_cases h : p ∈ E
      · have hp : p.1 ∈ A ∧ p.2 ∈ B := h
        rw [indicator_of_mem h, show majorant p = H p.1 * W₀ p.1 by simp [majorant, hp.1, hp.2]]
        exact mul_le_mul' le_rfl (hPoint p)
      · rw [indicator_of_notMem h]
        exact bot_le
    _ = ∫⁻ z in A, (H z * W₀ z) * openArmLiftedPinnedKernel b.side hr
        (subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j z) (openArmPinnedDiameterFail r R) ∂ν := by
      rw [Measure.lintegral_compProd hMaj, ← lintegral_indicator hA]
      apply lintegral_congr
      intro z
      change (∫⁻ a, A.indicator (H * W₀) z * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂K z) = _
      rw [lintegral_const_mul _ (measurable_const.indicator hB)]
      change A.indicator (H * W₀) z * (∫⁻ a, B.indicator 1 a ∂K z) = _
      rw [lintegral_indicator_one hB, hEv]
      by_cases hz : z ∈ A
      · simp only [indicator_of_mem hz, Pi.mul_apply]
      · simp only [indicator_of_notMem hz, zero_mul]
    _ ≤ _ := by
      unfold canonicalSubperiodBroadenedArmMass
      rw [← lintegral_const_mul' _ _ hC]
      exact setLIntegral_mono' hA fun z hz ↦ by
        let e := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j z
        let m (s : ℝ) (k : J) := canonicalSubperiodArmHeat b s τ σ (z.1.1, z.2) k (z.1.2 k.1)
        let B₀ := bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.1.1) *
          bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.2.1)
        let M := (W₀ z * B₀) * ∏ k ∈ Finset.univ.erase j, m r k
        let κ := openArmLiftedPinnedKernel b.side hr e (openArmPinnedDiameterFail r R)
        have hE : e = (fun _ ↦ (subperiodHalfAt z.2 j.2).1 (subperiodCanonicalAnchorTag τ σ j).1,
          fun _ ↦ z.1.2 j.1) := subperiodOuterArmEndpoint_canonical b τ σ j z
        have hBound : m r j * κ ≤ C * m (2 * r) j := by
          unfold κ m canonicalSubperiodArmHeat
          exact (hE ▸ hTail e)
        have hHeat : H z * W₀ z = M * m r j := by
          unfold H
          rw [subperiodOuterHeat_eq_product]
          change (B₀ * ∏ k : J, m r k) * W₀ z = _
          rw [← Finset.mul_prod_erase Finset.univ (m r) (Finset.mem_univ j)]
          unfold M
          ac_rfl
        change (H z * W₀ z) * κ ≤ C * (M * m (2 * r) j)
        rw [hHeat, mul_assoc, mul_left_comm C]
        exact mul_le_mul' le_rfl hBound

private theorem canonicalSubperiodDiameterLoss_le_armCount (r radius regularity clearance : ℝ)
    (anchorCap visitorCap : ℕ) (Q : Set X) (p : Lift) :
    canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p ≤
      (Finset.univ.filter (fun j : J ↦ p ∈ subperiodDiameterEvent b r (radius / 8) Q j)).card := by
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let F := Finset.univ.filter fun j : J ↦ p ∈ subperiodDiameterEvent b r (radius / 8) Q j
  have hSub : localCellLabels Q p.1.1.2 \ canonicalSubperiodShortTerminalMarks b D Q p ⊆ F.image Prod.fst := by
    intro i hi
    have hi' : p.1.1.2 i ∈ Q ∧ ¬ D.shortArmPair (canonicalSubperiodFreezeSample b p) i := by
      simp only [Finset.mem_sdiff, canonicalSubperiodShortTerminalMarks, Finset.mem_filter, mem_localCellLabels] at hi
      exact ⟨hi.1, fun h ↦ hi.2 ⟨hi.1, h⟩⟩
    have hFailure := hi'.2
    simp only [shortArmPair, not_forall, not_le] at hFailure
    obtain ⟨side, s, u, hu⟩ := hFailure
    exact Finset.mem_image.mpr ⟨(i, side), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1, s, u, hu⟩, rfl⟩
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

/-- The physical lost-label count is controlled by a Gaussian factor
times the explicit one-arm-broadened heat masses. The exterior factors
still use their original hard-sphere or soft path weights. -/
theorem exists_lintegral_canonicalSubperiodDiameterLoss_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ {l r : ℝ} (_hl : 0 < l) (hr : 0 < r)
      (τ σ : P) {radius : ℝ} (_hRadius : 0 ≤ radius) (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
      {Q : Set X} (_hQ : MeasurableSet Q),
      (∫⁻ p, (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ≥0∞)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) ≤
        C * ENNReal.ofReal (Real.exp (-c * (radius / 8) ^ 2 / r)) *
          ∑ j : J, canonicalSubperiodBroadenedArmMass b v l r τ σ Q j := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_openArmLiftedPinnedKernel_diameter_tail
  refine ⟨c, C, hc, hC, ?_⟩
  intro l r hl hr τ σ radius hRadius regularity clearance anchorCap visitorCap Q hQ
  let μ := canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
  let M := C * ENNReal.ofReal (Real.exp (-c * (radius / 8) ^ 2 / r))
  let E (j : J) := subperiodDiameterEvent b r (radius / 8) Q j
  have hE (j : J) : MeasurableSet (E j) := measurableSet_subperiodDiameterEvent b r (radius / 8) hQ j
  let f (j : J) := (E j).indicator (1 : Lift → ℝ≥0∞)
  have hf (j : J) : Measurable (f j) := measurable_const.indicator (hE j)
  have hBound (p : Lift) :
      (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ≥0∞) ≤
        ∑ j, f j p := by
    apply le_trans (Nat.cast_le.mpr (canonicalSubperiodDiameterLoss_le_armCount b r radius regularity clearance
      anchorCap visitorCap Q p))
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : p ∈ subperiodDiameterEvent b r (radius / 8) Q j <;> simp [f, E, h]
  calc
    _ ≤ ∫⁻ p, ∑ j, f j p ∂μ := lintegral_mono hBound
    _ = ∑ j : J, μ (E j) := by
      rw [lintegral_finsetSum _ (fun j _ ↦ hf j)]
      exact Finset.sum_congr rfl fun j _ ↦ lintegral_indicator_one (hE j)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ canonicalSubperiodLiftedBranch_diameterEvent_le b v hl hr τ σ hQ j
        (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top) (hTail b.side hr (by positivity))

private theorem exists_freeTorusHeatKernel_fixedSide_bound (L : SideLength) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x y : Torus L, freeTorusHeatKernel L t x y ≤ C := by
  obtain ⟨C, _, hC⟩ := wrappedGaussianPDF_bounded L (Real.toNNReal_pos.mpr (by positivity : 0 < 2 * t))
  refine ⟨∏ _ : Fin 3, ENNReal.ofReal C, (ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_ne_top.lt_top)).ne, ?_⟩
  intro x y
  exact Finset.prod_le_prod fun j _ ↦ hC (y j - x j)

theorem canonicalSubperiodBroadenedArmMass_ne_top {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : P) (Q : Set X) (j : J) : canonicalSubperiodBroadenedArmMass b v l r τ σ Q j ≠ ∞ := by
  obtain ⟨L₀, hL₀, hL⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hl
  obtain ⟨R₀, hR₀, hR⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hr
  obtain ⟨S₀, hS₀, hS⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side (by positivity : 0 < 2 * r)
  let M := ((∏ _ : I, L₀) * ∏ _ : I, L₀) * (∏ _ ∈ Finset.univ.erase j, R₀) * S₀
  have hM : M ≠ ∞ := by
    unfold M
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) hS₀ <;>
      exact (ENNReal.prod_lt_top (fun _ _ ↦ by first | exact hL₀.lt_top | exact hR₀.lt_top)).ne
  let ν := subperiodOuterRecordLaw b l
  have : IsFiniteMeasure ν := subperiodOuterRecordLaw_isFinite b hl
  have hPart (e : LabelledEndpoints b) : bridgeEndpointKernel b l (fun _ ↦ 1) e ≤ ∏ _ : I, L₀ := by
    rw [bridgeEndpointKernel_const_one_eq_prod]
    exact Finset.prod_le_prod fun k _ ↦ hL (e.1 k) (e.2 k)
  have hW (z : SubperiodOuterRecord b) : subperiodExteriorInteraction b v l z ≤ 1 := by
    apply (mul_le_mul' (interactionPathWeight_le_one b v hl.le _) (interactionPathWeight_le_one b v hl.le _)).trans_eq
    exact one_mul _
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hM (measure_ne_top ν univ)) ?_
  unfold canonicalSubperiodBroadenedArmMass
  calc
    _ ≤ ∫⁻ _ : SubperiodOuterRecord b in {z | z.1.2 j.1 ∈ Q}, M ∂ν := by
      apply lintegral_mono
      intro z
      have hRest : (∏ k ∈ Finset.univ.erase j, canonicalSubperiodArmHeat b r τ σ (z.1.1, z.2) k (z.1.2 k.1)) ≤
          ∏ _ ∈ Finset.univ.erase j, R₀ := Finset.prod_le_prod fun k _ ↦ hR _ _
      have hSingle : canonicalSubperiodArmHeat b (2 * r) τ σ (z.1.1, z.2) j (z.1.2 j.1) ≤ S₀ := hS _ _
      exact (mul_le_mul' (mul_le_mul' (mul_le_mul' (hW z) (mul_le_mul' (hPart _) (hPart _))) hRest) hSingle).trans_eq
        (by simp only [one_mul, M])
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_mul' le_rfl (measure_mono (subset_univ _))

/-- The real loss entering the normalized surviving-diagonal supply is
bounded by the same Gaussian factor and the canonical mixture of the
concrete one-arm-broadened masses. -/
theorem exists_canonicalSubperiodBranchAverage_DiameterLoss_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (T : Temperature) {l r : ℝ}
      (_hl : 0 < l) (hr : 0 < r) {radius : ℝ} (_hRadius : 0 ≤ radius) (regularity clearance : ℝ)
      (anchorCap visitorCap : ℕ) {Q : Set X} (_hQ : MeasurableSet Q) (_hVol : 0 < (volume : Measure X).real Q),
      let V := (volume : Measure X).real Q
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
          (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ) / V) ≤
        (canonicalSubperiodLiftedNormalization b v T).toReal *
          ∑ τ : P, ∑ σ : P,
            (C * ENNReal.ofReal (Real.exp (-c * (radius / 8) ^ 2 / r)) *
              ∑ j : J, canonicalSubperiodBroadenedArmMass b v l r τ σ Q j).toReal / V := by
  obtain ⟨c, C, hc, hC, hBranch⟩ := exists_lintegral_canonicalSubperiodDiameterLoss_le b v
  refine ⟨c, C, hc, hC, ?_⟩
  intro T l r hl hr radius hRadius regularity clearance anchorCap visitorCap Q hQ hVol V
  let f := canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q
  have hf : Measurable (fun p ↦ (f p : ℝ≥0∞)) := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    (measurable_canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap hQ)
  unfold canonicalSubperiodBranchAverage
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ ?_) ENNReal.toReal_nonneg
  let μ := canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
  have hReal := integral_toReal (μ := μ) hf.aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ENNReal.natCast_lt_top (n := f p))
  have hFin : C * ENNReal.ofReal (Real.exp (-c * (radius / 8) ^ 2 / r)) *
      ∑ j : J, canonicalSubperiodBroadenedArmMass b v l r τ σ Q j ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun j _ ↦ canonicalSubperiodBroadenedArmMass_ne_top b v hl hr τ σ Q j)
  change (∫ p, (f p : ℝ) / V ∂μ) ≤ _
  rw [integral_div, show (∫ p, (f p : ℝ) ∂μ) = (∫⁻ p, (f p : ℝ≥0∞) ∂μ).toReal from
    by simpa only [ENNReal.toReal_natCast] using hReal]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hFin
    (hBranch hl hr τ σ hRadius regularity clearance anchorCap visitorCap hQ)) hVol.le

end
end BoseEinstein
