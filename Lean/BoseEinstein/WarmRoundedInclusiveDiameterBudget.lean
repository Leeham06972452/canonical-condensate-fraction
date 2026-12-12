import BoseEinstein.WarmInclusiveDiameterShiftedCut
import BoseEinstein.WarmSparsePhysicalCutPressure

/-! The short-mark diameter coefficient on the same rounded warm witness. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology

open private measurable_sparseTorusEnvelopeReal' from BoseEinstein.SparseThinPressureMesh

noncomputable section

/-- The regions tested for the original whole-period marks are the
concentric half-cubes of the fine route cells. -/
def warmMarkHalfCore (L : SideLength) {m : ℕ} (i : Child m) : Set (Torus L) :=
  torusTrimmedMeshCell L i (1 / 4)

theorem warmMarkHalfCore_eq_terminalCube (L : SideLength) {m : ℕ} (i : Child m) :
    warmMarkHalfCore L i = torusTerminalCube L i (1 / 4) (fun _ ↦ (0 : Fin 1)) := by
  have h := iUnion_torusTerminalCube_eq_trimmed L (n := 1) (by decide) i (w := 1 / 4) (by norm_num)
  ext x
  rw [warmMarkHalfCore, ← h, mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ Subsingleton.elim j (fun _ ↦ 0) ▸ hj, fun hx ↦ ⟨fun _ ↦ 0, hx⟩⟩

/-- The Bernoulli marking rate for the same odd whole-period window. -/
def warmRoundedRouteMarkRate (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (k : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨η / (halfPieces k : ℝ), div_nonneg hη.1.le (by positivity),
    (div_le_self hη.1.le (by exact_mod_cast WholePeriodBath.halfPieces_pos k)).trans hη.2⟩

set_option maxHeartbeats 2200000 in
/-- At the rounded whole-period mark window, the exact removed-arm
coefficient uses the shifted cut Laplace estimate with an exponentially
small strength. The restored removal charge is explicit. -/
theorem exists_warmRoundedDiameterCoefficient_le_of_sparseCut :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ (b : Box) (v : Interaction) (T : Temperature) {m : ℕ} (_hm : 0 < m)
      (S : Finset (Child m)) [Nonempty S] (μ gain massDensity cut : ℝ),
      WarmRoundedWitnessSparseCutBound gain massDensity cut b v T μ S →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      let r := torusMeshWidth b.side m
      ∀ {t₀ : ℝ}, 0 < t₀ → t₀ ≤ 1 / 3 → T.val⁻¹ ≤ t₀ * r ^ 2 →
      let k := ⌊t₀ * r ^ 2 / T.val⁻¹⌋₊
      let A := ⋃ j ∈ S, warmMarkHalfCore b.side j
      ∀ (α : Icc (0 : ℝ) 1) (Q n : ℕ), halfPieces k ≤ Q → n * halfPieces k ≤ b.particles →
      let a := (α : ℝ) * C * Real.exp (-c / t₀)
      a ≤ cut * min 1 (T.val⁻¹ / r ^ 2) →
      (∫⁻ p, ∑ J ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k (r / 8) p) n,
        ∏ _i ∈ J, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤
      ENNReal.ofReal (Real.exp (μ * wholePeriodSegmentDuration T k * n +
        2 * Real.exp 1 * a * (massDensity * ((S.card : ℝ) * r ^ 3)) - (n : ℝ) * Real.log 2)) := by
  obtain ⟨c, c', C, hc, hc', hC, hRowCol⟩ := exists_wholePeriodCenteredPinMass_row_col_le
  let K := Real.exp (2 + 1 / (4 * (c' / 1)))
  refine ⟨2 * C * K, c, by positivity, hc, ?_⟩
  intro b v T m hm S hS μ gain massDensity cut hCut hZ hBath r t₀ ht₀ htMax hClock k A α Q n hQ hn a haCut
  let z (j : S) := torusMeshCenter b.side j.val
  let s := wholePeriodSegmentDuration T k
  let d := coldCoverDistance b.side (2 * r) z
  let W := sparseTorusEnvelopeReal b.side r z
  let ψ (x : Torus b.side) := a * W x
  let cost := 2 * Real.exp 1 * a * (massDensity * ((S.card : ℝ) * r ^ 3))
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hs : 0 < s := wholePeriodSegmentDuration_pos T k
  have ht : s ≤ (1 : ℝ) * r ^ 2 := by
    have h := (wholePeriodSegmentDuration_floor_bounds T ht₀ hClock).2
    change s ≤ 3 * t₀ * r ^ 2 at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right htMax (sq_nonneg r)])
  have ha : 0 ≤ a := by dsimp only [a, K]; positivity [α.property.1]
  have hA : MeasurableSet A := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell _ j _
  have hCov (y : Torus b.side) (hy : y ∈ A) : y ∈ coldCoverRegion b.side (2 * r) z := by
    obtain ⟨j, hj, hmem⟩ : ∃ j ∈ S, y ∈ warmMarkHalfCore b.side j := by
      simpa only [A, mem_iUnion, exists_prop] using hy
    have hHome : y ∈ torusMeshCell b.side j := by
      rw [warmMarkHalfCore_eq_terminalCube] at hmem
      exact torusTerminalCube_subset_meshCell b.side hm (by decide : 0 < 1) j (fun _ ↦ 0)
        (by norm_num) (by norm_num) hmem
    exact ⟨⟨j, hj⟩, (sparseField_torusMeshCell_dist_center_le b.side hm j hHome).trans_lt (by linarith)⟩
  have hRows := hRowCol T ht₀ hr hClock b.side hA d
    (coldCoverDistance_nonneg b.side _ z) (fun x y hy ↦ coldCoverDistance_le_torusDistance b.side _ z x y (hCov y hy)) α
  have hW : Measurable W := measurable_sparseTorusEnvelopeReal' b.side r z
  have hψ : Measurable ψ := hW.const_mul a
  have hψ₀ (x : Torus b.side) : 0 ≤ ψ x :=
    mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have hEstimate (x : Torus b.side) :
      ENNReal.ofReal ((α : ℝ) * C * Real.exp (-c / t₀) * Real.exp (-c' * d x ^ 2 / s)) ≤
        ENNReal.ofReal (ψ x / 2) := by
    have hG := coldCoverGaussian_le_sparseTorusEnvelope b.side z hc' (by norm_num : (0 : ℝ) < 1) hs hr ht 2 x
    have hD : 0 ≤ (α : ℝ) * C * Real.exp (-c / t₀) := by positivity [α.property.1]
    rw [ENNReal.ofReal_mul hD]
    refine (mul_le_mul' le_rfl hG).trans_eq ?_
    rw [show Real.exp (2 + 1 / (4 * (c' / 1))) = K from rfl, sparseTorusEnvelope_eq_ofReal]
    change ENNReal.ofReal ((α : ℝ) * C * Real.exp (-c / t₀)) *
      (ENNReal.ofReal K * ENNReal.ofReal (W x)) = ENNReal.ofReal (ψ x / 2)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K), ← ENNReal.ofReal_mul hD]
    congr 1
    dsimp only [ψ, a]
    ring
  have hShift := hCut.2 (n * halfPieces k) hn a ⟨ha, haCut⟩
  have hSum (x : Configuration (b.withParticles (b.particles - n * halfPieces k))) :
      cutFieldSum (b.withParticles (b.particles - n * halfPieces k)) ψ x =
        a * cutFieldSum (b.withParticles (b.particles - n * halfPieces k)) W x := by
    simp only [ψ, cutFieldSum, Finset.mul_sum]
  have h := lintegral_wholePeriodDiameterCoefficient_le_shifted_exp_cost b v T hZ hA hQ (r / 8) α n hn
    ψ hψ hψ₀ μ cost (hBath _ (Nat.sub_le _ _))
    (fun x ↦ (hRows.1 x).trans (hEstimate x)) (fun x ↦ (hRows.2 x).trans (hEstimate x))
    (by simpa only [hSum] using hShift)
  refine h.trans_eq ?_
  congr 2
  dsimp only [wholePeriodSegmentDuration, cost]
  push_cast
  ring

private theorem tendsto_warmMark_exp_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c / t) / t) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply h.congr
  intro t
  simp only [Function.comp_apply, Real.rpow_one, div_eq_mul_inv, mul_comm (t⁻¹)]

set_option maxHeartbeats 2300000 in
/-- Both positive terms in the rounded diameter coefficient are small.
The localization term is made small by the mark clock, then dilution
controls the restored charge for every removed window. -/
theorem eventually_warmRoundedDiameterCoefficient_small
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain massDensity cut loss charge : ℝ}
    (hCut : 0 < cut) (hLoss : 0 < loss) (hCharge : 0 < charge)
    {coarseMultiplier : ℝ}
    (hSparse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain massDensity cut b w τ μ S) coarseMultiplier) :
    ∀ᶠ t₀ : ℝ in 𝓝[>] 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ _ m S ↦
      let r := torusMeshWidth b.side m
      let k := ⌊t₀ * r ^ 2 / τ.val⁻¹⌋₊
      let A := ⋃ j ∈ S, warmMarkHalfCore b.side j
      ∀ (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1), let α := warmRoundedRouteMarkRate η hη k
      ∀ Q n : ℕ, halfPieces k ≤ Q → n * halfPieces k ≤ b.particles →
      (∫⁻ p, ∑ J ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b τ A Q k (r / 8) p) n,
        ∏ _i ∈ J, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b w τ) ≤
        ENNReal.ofReal (Real.exp (charge * n + loss * (α : ℝ) * ((S.card : ℝ) * r ^ 3) - (n : ℝ) * Real.log 2))) coarseMultiplier := by
  obtain ⟨C, c, hC, hc, hDiam⟩ := exists_warmRoundedDiameterCoefficient_le_of_sparseCut
  let B := 2 * (idealTemperature 1 * θ)⁻¹
  have hB₀ : 0 < (idealTemperature 1 * θ)⁻¹ := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let w (i : ℕ) := v.densityDilation (hρ i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let μ (i : ℕ) := 108 / rescaledKineticCoefficient * (w i).scatteringLength
  have hβ := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hμ : Tendsto μ atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [μ, w, Interaction.scatteringLength_densityDilation, zero_mul, mul_zero, Function.comp_apply]
      using (h.mul_const v.scatteringLength).const_mul (108 / rescaledKineticCoefficient)
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hTime : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 / 3 := nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hCutTend : Tendsto (fun t : ℝ ↦ C * (Real.exp (-c / t) / t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_warmMark_exp_div_nhdsGT_zero hc).const_mul C
  have hCutScale := hCutTend.eventually_lt_const hCut
  have hExp : Tendsto (fun t : ℝ ↦ Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto (fun t : ℝ ↦ c * t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop hc
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)
  let D := 2 * Real.exp 1 * C * massDensity
  have hLossTend : Tendsto (fun t : ℝ ↦ D * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hExp.const_mul D
  have hLossScale := hLossTend.eventually_lt_const hLoss
  filter_upwards [hPos, hTime, hCutScale, hLossScale] with t₀ ht₀ htMax htCut htLoss
  unfold EventuallyColdRoundedWitnesses at hSparse ⊢
  filter_upwards [hSparse, eventually_ge_atTop (max 1 (Real.sqrt (B / t₀)))] with nominal hSparse hNom
  let rMax := (base : ℝ) * nominal
  have hNom₀ : 1 ≤ nominal := (le_max_left _ _).trans hNom
  have hChargeScale : Tendsto (fun i ↦ μ i * (3 * t₀ * rMax ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hμ.mul_const (3 * t₀ * rMax ^ 2)
  have hLimitB : (idealTemperature 1 * θ)⁻¹ < B := by dsimp only [B]; linarith only [hB₀]
  filter_upwards [hSparse, hPart, hβ.eventually_lt_const hLimitB,
    hChargeScale.eventually_lt_const hCharge] with i hiSparse hiPart hiβ hiCharge
  filter_upwards [hiSparse, hiPart] with box hbSparse hbPart
  intro b w' τ' K mesh m r j d V hV hValid r' k A η hη α Q n hQ hn
  let μ' := μ i
  let S := subperiodWitnessSites V hValid
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hRound : r ∈ Ico nominal rMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal rMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr : 0 < r := zero_lt_one.trans_le (hNom₀.trans hRound.1)
  have hPeriod : τ'.val⁻¹ ≤ t₀ * r ^ 2 := calc
    _ ≤ B := hiβ.le
    _ = t₀ * (Real.sqrt (B / t₀)) ^ 2 := by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ ht₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans
      (hNom.trans hRound.1)) _) ht₀.le
  have hβr : τ'.val⁻¹ / r ^ 2 ≤ t₀ := (div_le_iff₀ (sq_pos_of_pos hr)).2 hPeriod
  have hP : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  have hDuration := wholePeriodSegmentDuration_floor_bounds τ' ht₀ hPeriod
  have hα : (α : ℝ) ≤ (τ'.val⁻¹ / r ^ 2) / t₀ := by
    apply (le_div_iff₀ ht₀).2
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    have hηα : (α : ℝ) * (halfPieces k : ℝ) = η := div_mul_cancel₀ _ hP.ne'
    have h := mul_le_mul_of_nonneg_left hDuration.1 α.property.1
    change (α : ℝ) * (t₀ * r ^ 2) ≤ (α : ℝ) * ((halfPieces k : ℝ) * τ'.val⁻¹) at h
    calc
      _ = (α : ℝ) * (t₀ * r ^ 2) := mul_assoc _ _ _
      _ ≤ (α : ℝ) * ((halfPieces k : ℝ) * τ'.val⁻¹) := h
      _ = η * τ'.val⁻¹ := by rw [← mul_assoc, hηα]
      _ ≤ _ := mul_le_of_le_one_left (inv_nonneg.mpr τ'.property.le) hη.2
  have hSmall : (α : ℝ) * C * Real.exp (-c / t₀) ≤ cut * min 1 (τ'.val⁻¹ / r ^ 2) := by
    rw [min_eq_right (hβr.trans (by linarith only [htMax]))]
    calc
      _ ≤ ((τ'.val⁻¹ / r ^ 2) / t₀) * C * Real.exp (-c / t₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hC) (Real.exp_nonneg _)
      _ = (C * (Real.exp (-c / t₀) / t₀)) * (τ'.val⁻¹ / r ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htCut.le (div_nonneg (inv_nonneg.mpr τ'.property.le) (sq_nonneg _))
  have hμ₀ : 0 ≤ μ' := mul_nonneg (div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)
    (w i).scatteringLength_pos.le
  have hCharge' : μ' * wholePeriodSegmentDuration τ' k ≤ charge := calc
    _ ≤ μ' * (3 * t₀ * r ^ 2) := mul_le_mul_of_nonneg_left hDuration.2 hμ₀
    _ ≤ μ' * (3 * t₀ * rMax ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le hRound.2.le _) (by positivity)) hμ₀
    _ ≤ _ := hiCharge.le
  have hCost : 2 * Real.exp 1 * ((α : ℝ) * C * Real.exp (-c / t₀)) * (massDensity * ((S.card : ℝ) * r ^ 3)) ≤
      loss * (α : ℝ) * ((S.card : ℝ) * r ^ 3) := by
    calc
      _ = (D * Real.exp (-c / t₀)) * (α : ℝ) * ((S.card : ℝ) * r ^ 3) := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htLoss.le α.property.1) (by positivity)
  let _ : Nonempty S := by
    have hCard : 0 < S.card := by rw [card_subperiodWitnessSites]; exact Finset.card_pos.mpr hV.1
    exact (Finset.card_pos.mp hCard).to_subtype
  have hZ : 0 < interactionPartitionFunction b w' τ' := (hbPart 0 (Nat.zero_le _)).2.1
  have hBath (x : ℕ) (hx : x ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles x) w' τ' := by
    have h := (hbPart (b.particles - x) (Nat.sub_le _ _)).1
    change 0 < interactionPartitionFunction (b.withParticles (b.particles - (b.particles - x))) w' τ' at h
    rwa [Nat.sub_sub_self hx] at h
  exact (hDiam b w' τ' hm S μ' gain massDensity cut (hbSparse mesh V hV hValid) hZ hBath ht₀ htMax hPeriod
    α Q n hQ hn hSmall).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_right hCharge' (Nat.cast_nonneg n)) hCost) _)))

end
end BoseEinstein
