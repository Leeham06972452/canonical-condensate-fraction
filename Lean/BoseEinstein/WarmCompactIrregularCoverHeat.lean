import BoseEinstein.WarmCompactIrregularBridgeTail
import BoseEinstein.WarmCompactVisitorBridgeMoment

/-! A positive Gaussian envelope for the exact warm irregular visiting score. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

open private bridgeEndpointKernel_scaledExpSub_le_visit_cauchy
  from BoseEinstein.CanonicalColdLocalizedBridgeMoment
open private bridgeEndpointKernel_scaledExpSub_le_event_cauchy
  from BoseEinstein.CanonicalColdWeightedIrregularMajorant

noncomputable section

private theorem exists_compact_warmHeatKernel_quarter_le {sMin sMax : ℝ} (hMin : 0 < sMin)
    (hBand : sMin ≤ sMax) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (L : SideLength) {s : ℝ}, sMin ≤ s → s ≤ sMax → 2 * s ≤ L.val ^ 2 →
      ∀ x y : Torus L, (freeTorusHeatKernel L (2 * s) x y) ^ (1 / 4 : ℝ) ≤
        C * freeTorusHeatKernel L (16 * s) x y := by
  obtain ⟨D, hD, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  have hMax : 0 < sMax := hMin.trans_le hBand
  let A := D / (Real.sqrt (2 * sMin)) ^ 3
  let B := ((Real.sqrt (4 * Real.pi * (16 * sMax)))⁻¹) ^ 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨ENNReal.ofReal (A ^ (1 / 4 : ℝ) / B), ENNReal.ofReal_ne_top, ?_⟩
  intro L s hsMin hsMax hL x y
  have hs : 0 < s := hMin.trans_le hsMin
  let d := torusDistance L x y
  let b := ((Real.sqrt (4 * Real.pi * (16 * s)))⁻¹) ^ 3
  have hb : 0 < b := by dsimp only [b]; positivity
  have hB' : B ≤ b := by
    dsimp only [B, b]
    apply pow_le_pow_left₀ (by positivity) _ 3
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact Real.sqrt_le_sqrt (by gcongr)
  obtain ⟨v, _, hv, hLo⟩ := exists_deletionArmDirectGaussian_lift_le L (16 * s) x y
  have hL' : ENNReal.ofReal (B * Real.exp (-d ^ 2 / (64 * s))) ≤ freeTorusHeatKernel L (16 * s) x y := by
    rw [deletionArmDirectGaussian_eq (by positivity : 0 < 16 * s), hv,
      show 4 * (16 * s) = 64 * s by ring] at hLo
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB' (Real.exp_nonneg _))).trans hLo
  have hU : freeTorusHeatKernel L (2 * s) x y ≤ ENNReal.ofReal (A * Real.exp (-d ^ 2 / (16 * s))) := by
    refine (hHeat L (by positivity : 0 < 2 * s) hL x y).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show 8 * (2 * s) = 16 * s by ring]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact div_le_div_of_nonneg_left hD (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) 3)
  refine (ENNReal.rpow_le_rpow hU (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (by norm_num),
    Real.mul_rpow hA (Real.exp_nonneg _), ← Real.exp_mul,
    show -(d ^ 2) / (16 * s) * (1 / 4 : ℝ) = -(d ^ 2) / (64 * s) by ring]
  refine le_trans ?_ (mul_le_mul' le_rfl hL')
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hA _) hB.le), ← mul_assoc,
    div_mul_cancel₀ _ hB.ne']

private theorem warmLocalizedHeatTest_quarter_le (b : Box) {s c : ℝ} (hs : 0 < s)
    (d : Torus b.side → ℝ) (e : LabelledEndpoints (b.withParticles 1)) (A : ℝ≥0∞)
    (hHeat : (freeTorusHeatKernel b.side (2 * s) (e.1 0) (e.2 0)) ^ (1 / 4 : ℝ) ≤
      A * freeTorusHeatKernel b.side (16 * s) (e.1 0) (e.2 0)) :
    (coldSingletonLocalizedHeatTest b s (fun x ↦ Real.exp (-(2 * c) * d x ^ 2 / s)) e) ^ (1 / 4 : ℝ) ≤
      A * coldSingletonLocalizedHeatTest b (8 * s) (fun x ↦ Real.exp (-(c / 2) * d x ^ 2 / s)) e := by
  unfold coldSingletonLocalizedHeatTest
  rw [ofReal_coldLocalizedHeatKernel b.side hs,
    ofReal_coldLocalizedHeatKernel b.side (show 0 < 8 * s by positivity),
    show s + s = 2 * s by ring, show 8 * s + 8 * s = 16 * s by ring]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hExp (x : Torus b.side) :
      (ENNReal.ofReal (Real.sqrt (Real.exp (-(2 * c) * d x ^ 2 / s)))) ^ (1 / 4 : ℝ) =
        ENNReal.ofReal (Real.sqrt (Real.exp (-(c / 2) * d x ^ 2 / s))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Real.exp_nonneg _), ← Real.exp_mul, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 2
    ring
  rw [hExp, hExp]
  exact (mul_le_mul' (mul_le_mul' le_rfl hHeat) le_rfl).trans_eq (by ac_rfl)

/-- Compact warm durations admit one positive localized kernel majorant,
with an exceptional charge that tends to zero independently of the
mesh witness, the box, and both endpoint pins. -/
theorem exists_bridgeEndpointKernel_warmExtendedIrregularScore_le_coverHeat
    {tMin tMax η : ℝ} (hMin : 0 < tMin) (hBand : tMin ≤ tMax) (hη : 0 ≤ η) :
    ∃ (c : ℝ) (charge : ℝ → ℝ≥0∞), 0 < c ∧ (∀ u, charge u ≠ ∞) ∧
      Tendsto (fun u ↦ (charge u).toReal) (𝓝[>] 0) (𝓝 0) ∧
      ∀ (b : Box) {t : ℝ}, tMin ≤ t → t ≤ tMax → 2 * (t + t) ≤ b.side.val ^ 2 →
        ∀ {m : ℕ}, 0 < m → 1 ≤ torusMeshWidth b.side m → ∀ (S : Finset (Child m)) [Nonempty S],
        ∀ {u : ℝ}, 0 < u → (∀ j, 2 * goodSiteOscillationTime u j ≤ t) →
        ∀ e : LabelledEndpoints (b.withParticles 1),
          let s := t + t
          let R := torusMeshWidth b.side m
          let E := coldNativeExtendedIrregular b.side s u
          let ψ := fun x ↦ Real.exp (-c * coldCoverDistance b.side (201 * R)
            (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / s)
          bridgeEndpointKernel (b.withParticles 1) s
            (fun ω ↦ ENNReal.ofReal (Real.exp (coldNativeUpperSiteScore b S R η E ω) - 1)) e ≤
            charge u * coldSingletonLocalizedHeatTest b (8 * s) ψ e := by
  obtain ⟨c, K, hc, hK, hVisit⟩ := exists_bridgeEndpointKernel_coldArcVisitWeight_le
  obtain ⟨c₀, M, B, hc₀, hM, hB, hRare⟩ :=
    exists_compact_bridgeEndpointKernel_warmExtendedIrregular_le (tMax := tMax) hMin
  obtain ⟨D, hD, hMoment⟩ := exists_compact_bridgeEndpointKernel_meshVisitorExp_le hMin hBand
    (show 0 ≤ 4 * η by positivity)
  obtain ⟨H, hH, hHeat⟩ := exists_compact_warmHeatKernel_quarter_le
    (sMin := tMin + tMin) (sMax := tMax + tMax) (by positivity) (add_le_add hBand hBand)
  let P (u : ℝ) := 2 * (B * (coldBridgeIrregularNoiseBound tMax u c₀ M false +
    coldBridgeIrregularNoiseBound tMax u c₀ M true))
  let C := D ^ (1 / 2 : ℝ) * K ^ (1 / 4 : ℝ) * H
  let charge (u : ℝ) := C * (P u) ^ (1 / 4 : ℝ)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.ne)) hH
  have hNoise (u : ℝ) (j : Bool) : coldBridgeIrregularNoiseBound tMax u c₀ M j ≠ ∞ := by
    unfold coldBridgeIrregularNoiseBound
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top)
  have hP (u : ℝ) : P u ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top hB (ENNReal.add_ne_top.mpr ⟨hNoise u false, hNoise u true⟩))
  have hCharge (u : ℝ) : charge u ≠ ∞ :=
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hP u))
  have hLimit : Tendsto (fun u ↦ (charge u).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [charge, ENNReal.toReal_mul, mul_zero, P] using
      (tendsto_coldBridgeIrregularFactor_toReal_zero (hMin.trans_le hBand) hc₀ (K := B) hM).const_mul C.toReal
  refine ⟨c / 2, charge, by positivity, hCharge, hLimit, ?_⟩
  intro b t htMin htMax hSide m hm hWidth S hS u hu hτ e s R E ψ
  let L := b.side
  let a (i : S) := torusMeshCenter L i.val
  let A := coldCoverRegion L (201 * R) a
  let d := coldCoverDistance L (201 * R) a
  let F := coldNativeUpperSiteScore b S R η E
  let w (ω : ConfigurationPath 1 L) := ENNReal.ofReal (Real.exp (F ω) - 1)
  let V := coldSingletonLocalizedHeatTest b s (fun x ↦ Real.exp (-(2 * c) * d x ^ 2 / s))
  let W := bridgeEndpointKernel (b.withParticles 1) s w e
  have ht : 0 < t := hMin.trans_le htMin
  have hs : 0 < s := add_pos ht ht
  have hT : t ≤ L.val ^ 2 := (show t ≤ 2 * (t + t) by linarith).trans hSide
  have hE : MeasurableSet E := (isOpen_coldNativeExtendedIrregular L s u).measurableSet
  have hA := isOpen_coldCoverRegion L (201 * R) a
  obtain ⟨hHome, hGeom⟩ := coldNativeSiteOverlap_geometry L hm hWidth
  have hF : Measurable F :=
    measurable_testedMeshVisitorWeight S (torusMeshCenter L) (200 * R) coldNativeSiteOverlap η hE
  have hF₀ := testedMeshVisitorWeight_nonneg S (torusMeshCenter L) (200 * R) coldNativeSiteOverlap hη E
  have hOffE : ∀ ω ∉ E, F ω = 0 := fun ω hω ↦ by
    simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_notMem hω]
  have hOffA (ω : ConfigurationPath 1 L) (h : ω ∉ coldArcVisit L A) : F ω = 0 := by
    have hNo : canonicalPathVisitedSites S (torusMeshCenter L) (200 * R) ω = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hjS, v, hv⟩ := Finset.mem_filter.mp hj
      rw [OAI.HardSphere.torusDistance_comm] at hv
      exact h ⟨v, ⟨⟨j, hjS⟩, hv.trans_lt (by linarith only [show 1 ≤ R from hWidth])⟩⟩
    dsimp only [L] at hNo
    by_cases hω : ω ∈ E
    · simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_mem hω, hNo,
        Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
    · exact hOffE ω hω
  have hFD : bridgeEndpointKernel (b.withParticles 1) s
      (fun ω ↦ ENNReal.ofReal (Real.exp (4 * F ω))) e ≤ D := by
    have h4 (ω : ConfigurationPath 1 L) : 4 * F ω =
        testedMeshVisitorWeight S (torusMeshCenter L) (200 * R) coldNativeSiteOverlap (4 * η) E ω := by
      by_cases hω : ω ∈ E
      · simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_of_mem hω]
        ring
      · simp [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, hω]
    simp_rw [h4]
    exact hMoment htMin htMax L hm hT S (torusMeshCenter L) (fun i _ ↦ hHome i)
      coldNativeSiteOverlap hGeom E e
  have hVisit' : bridgeEndpointKernel (b.withParticles 1) s (coldArcVisitWeight L A 1) e ≤ K * V e := by
    simpa only [one_mul] using hVisit b hs hA d (coldCoverDistance_nonneg _ _ _)
      (coldCoverDistance_le_torusDistance _ _ _) 1 e
  have hV : W ≤ D ^ (1 / 2 : ℝ) * (K * V e) ^ (1 / 2 : ℝ) := by
    have h := bridgeEndpointKernel_scaledExpSub_le_visit_cauchy b hs hA hF hF₀ hOffA zero_le_one le_rfl e
    simp only [ENNReal.ofReal_one, one_mul] at h
    exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hFD (by norm_num))
      (ENNReal.rpow_le_rpow hVisit' (by norm_num)))
  have hR : W ≤ D ^ (1 / 2 : ℝ) * (P u) ^ (1 / 2 : ℝ) := by
    have h := bridgeEndpointKernel_scaledExpSub_le_event_cauchy b hs hE hF hF₀ hOffE zero_le_one le_rfl e
    simp only [ENNReal.ofReal_one, one_mul] at h
    exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hFD (by norm_num))
      (ENNReal.rpow_le_rpow (hRare htMin htMax L hT hu hτ e) (by norm_num)))
  have hHalf (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hQuarter (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_mul, show (1 / 2 * (1 / 2) : ℝ) = 1 / 4 by norm_num]
  have hCombined : W ≤ D ^ (1 / 2 : ℝ) * K ^ (1 / 4 : ℝ) * (V e) ^ (1 / 4 : ℝ) * (P u) ^ (1 / 4 : ℝ) := by
    rw [← hHalf W]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hV (by norm_num))
      (ENNReal.rpow_le_rpow hR (by norm_num))).trans_eq ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hQuarter]
    rw [show D ^ (1 / 4 : ℝ) * (K ^ (1 / 4 : ℝ) * (V e) ^ (1 / 4 : ℝ)) *
        (D ^ (1 / 4 : ℝ) * (P u) ^ (1 / 4 : ℝ)) =
      (D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) * K ^ (1 / 4 : ℝ) * (V e) ^ (1 / 4 : ℝ) *
      (P u) ^ (1 / 4 : ℝ) by ac_rfl,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num]
  have hQ := warmLocalizedHeatTest_quarter_le b (c := c) hs d e H
    (hHeat b.side (add_le_add htMin htMin) (add_le_add htMax htMax) hSide (e.1 0) (e.2 0))
  exact hCombined.trans ((mul_le_mul' (mul_le_mul' le_rfl hQ) le_rfl).trans_eq
    (by dsimp only [charge, C, ψ, d, a, L]; ac_rfl))

end
end BoseEinstein


