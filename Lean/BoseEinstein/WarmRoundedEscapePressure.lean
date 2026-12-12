import BoseEinstein.WarmRoundedEscapeBridge

/-! Quarter-probe escape under the canonical warm half-period law. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

open private coldNativeUpperDegreeCharge from BoseEinstein.ColdNativeUpperSitePressure
open private measure_exp_score_ge_le from BoseEinstein.CanonicalColdEligibleSupply

noncomputable section

private theorem measure_canonicalLoop_probeEscapeTail_of_moment
    (b : Box) (v : Interaction) (T : Temperature) {D A : Set (Torus b.side)}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (i : Bool) (n : ℕ) {Y : ℝ}
    (hMoment : let E := canonicalProbeEscapeEvent b.side D A
      let α : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
      (∫⁻ p, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b (E.indicator 1)
          (canonicalMarkedFirstHalf b T p))) ∂canonicalMarkedLoopMeasure b v T α) ≤
        ENNReal.ofReal (Real.exp Y)) :
    canonicalLoopMeasure b v T {p | n ≤ (canonicalProbeEscapingLabels b D A
        (canonicalLoopHalfPath b T i p)).card} ≤ ENNReal.ofReal (Real.exp (Y - n)) := by
  let E := canonicalProbeEscapeEvent b.side D A
  let α : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let F (ω : ConfigurationPath b.particles b.side) : ℝ :=
    (canonicalHalfTestedLabels b E ω).card
  have hE := measurableSet_canonicalProbeEscapeEvent b.side hD hA
  have hF : Measurable F := (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_card_canonicalHalfTestedLabels b hE)
  have hScore (ω : ConfigurationPath b.particles b.side) : canonicalColdArcTotalScore b
      (E.indicator 1) ω = F ω := by
    simp only [canonicalColdArcTotalScore, F, canonicalHalfTestedLabels, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : singleSegment ω j ∈ E <;> simp [hj]
  change (∫⁻ p, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b (E.indicator 1)
    (canonicalMarkedFirstHalf b T p))) ∂canonicalMarkedLoopMeasure b v T α) ≤ _ at hMoment
  simp_rw [hScore] at hMoment
  rw [← lintegral_map (hF.exp.ennreal_ofReal) (measurable_canonicalMarkedFirstHalf b T),
    map_canonicalMarkedLoopMeasure_firstHalf] at hMoment
  simp_rw [canonicalProbeEscapingLabels_eq_testedLabels]
  let H : Set (ConfigurationPath b.particles b.side) := {ω | (n : ℝ) ≤ F ω}
  have hH : MeasurableSet H := measurableSet_le measurable_const hF
  have hEvent : {p | n ≤ (canonicalHalfTestedLabels b (canonicalProbeEscapeEvent b.side D A)
      (canonicalLoopHalfPath b T i p)).card} = canonicalLoopHalfPath b T i ⁻¹' H := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, H, F, Nat.cast_le, E]
  rw [hEvent, (measurePreserving_canonicalLoopHalfPath b v T i).measure_preimage hH.nullMeasurableSet]
  exact measure_exp_score_ge_le (canonicalHalfPathMeasure b v T) hF hMoment

set_option maxHeartbeats 3700000 in
/-- A uniform compact band of physical half-periods has a joint escape
tail on every sufficiently large fine mesh, with the weighted sparse
cut estimate at the same witness. -/
theorem exists_warmRoundedHalfEscapeBound_of_shiftedCut
    {sMin sMax gain mass cut unmarked : ℝ}
    (hsMin : 0 < sMin) (hsBand : sMin ≤ sMax) (hMass : 0 ≤ mass) (hCut : 0 < cut)
    (hu : 0 < unmarked) :
    ∃ rMin : ℝ, ∀ (b : Box) (v : Interaction) (T : Temperature) {μ : ℝ},
      sMin ≤ T.val⁻¹ / 2 → T.val⁻¹ / 2 ≤ sMax → 2 * sMax ≤ b.side.val ^ 2 → μ ≤ 1 →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      ∀ {m : ℕ}, 0 < m → rMin ≤ torusMeshWidth b.side m → ∀ (S : Finset (Child m)), S.Nonempty →
      WarmRoundedWitnessSparseCutBound gain mass cut b v T μ S →
      WarmRoundedHalfEscapeBound unmarked (unmarked / 8) b v T S := by
  obtain ⟨a, c, C, ha, hc, hC, hBridge⟩ := exists_bridgeEndpointKernel_warmQuarterEscape_le
  obtain ⟨H, hH, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  have hsMax : 0 < sMax := hsMin.trans_le hsBand
  let D₀ := Real.exp (2 + 1 / (4 * ((c / 2) / sMax)))
  let M := H / (Real.sqrt (2 * sMin)) ^ 3
  let J := 2 * M * D₀ * 6 ^ 3 + 4 * Real.exp 1 * D₀ * mass
  let a₀ := min 1 (2 * sMin)
  let θ₀ := min (1 / 2 : ℝ) (min (cut * a₀ / (2 * D₀)) (1 / (J + 1)))
  have hD₀ : 0 < D₀ := Real.exp_pos _
  have hM : 0 ≤ M := div_nonneg hH (by positivity)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have ha₀ : 0 < a₀ := lt_min zero_lt_one (by positivity)
  have hθ₀ : 0 < θ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hAsymptotic : Tendsto (fun r : ℝ ↦ (Real.exp sMax * C.toReal) *
      (r ^ 3 * Real.exp (-(a / sMax) * r))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (a / sMax) (div_pos ha hsMax)).const_mul
      (Real.exp sMax * C.toReal)
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat, Function.comp_def, mul_zero] using h
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hAsymptotic.eventually_lt_const (by positivity : 0 < θ₀ / 2))
  let rMin := max 1 (max r₀ (8 * (1 + Real.log 2) / unmarked))
  refine ⟨rMin, ?_⟩
  intro b v T μ hsLow hsHigh hSide hμ hZ hBath m hm hrMin S hS hSparse
  let : Nonempty S := hS.to_subtype
  let r := torusMeshWidth b.side m
  let s := T.val⁻¹ / 2
  change sMin ≤ s at hsLow
  change s ≤ sMax at hsHigh
  let θ := θ₀ / r ^ 3
  let q := C * ENNReal.ofReal (Real.exp (-a * r ^ 2 / s))
  let D := warmMarkQuarterUnion b.side S
  let A := ⋃ j ∈ S, warmMarkHalfCore b.side j
  let E := canonicalProbeEscapeEvent b.side D A
  let ψ := coldCoverGaussianProfile b.side (fun i : S ↦ torusMeshCenter b.side i.val) (2 * r) c s
  have hs : 0 < s := hsMin.trans_le hsLow
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hrMin
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hr₃ : 1 ≤ r ^ 3 := one_le_pow₀ hr₁
  have hθ : 0 < θ := div_pos hθ₀ (by positivity)
  have hθHalf : θ ≤ 1 / 2 := (div_le_self hθ₀.le hr₃).trans (min_le_left _ _)
  have haScale : a₀ / r ^ 3 ≤ min 1 (T.val⁻¹ / r ^ 2) := by
    refine le_min ((div_le_self ha₀.le hr₃).trans (min_le_left _ _)) ?_
    have h₁ : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr₁ (by norm_num)
    have h₂ : 2 * sMin ≤ T.val⁻¹ := by change sMin ≤ T.val⁻¹ / 2 at hsLow; linarith only [hsLow]
    exact (div_le_div_of_nonneg_right (min_le_right (1 : ℝ) (2 * sMin)) (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) h₁).trans
        (div_le_div_of_nonneg_right h₂ (by positivity)))
  have hθCut : 2 * θ * D₀ ≤ cut * min 1 (T.val⁻¹ / r ^ 2) := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_left (cut * a₀ / (2 * D₀)) (1 / (J + 1)))
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * D₀)).mp h
    calc
      _ = (θ₀ * (2 * D₀)) / r ^ 3 := by dsimp only [θ]; ring
      _ ≤ (cut * a₀) / r ^ 3 := div_le_div_of_nonneg_right h' (by positivity)
      _ = cut * (a₀ / r ^ 3) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left haScale hCut.le
  have hθJ : θ₀ * J ≤ 1 := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (cut * a₀ / (2 * D₀)) (1 / (J + 1)))
    have h' := (le_div_iff₀ (by positivity : 0 < J + 1)).mp h
    nlinarith only [h', hθ₀]
  have hChargeSmall : Real.exp sMax * q.toReal ≤ θ / 2 := by
    have h := hr₀ r ((le_max_left r₀ _).trans ((le_max_right (1 : ℝ) _).trans hrMin))
    have hExp : -a * r ^ 2 / s ≤ -(a / sMax) * r := by
      have h₁ : r ≤ r ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr.le]
      have h₂ := div_le_div_of_nonneg_left (mul_nonneg ha.le (sq_nonneg r)) hs hsHigh
      rw [neg_mul, neg_div, neg_mul]
      exact neg_le_neg ((by
        simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₁ ha.le) hsMax.le :
            a / sMax * r ≤ a * r ^ 2 / sMax).trans h₂)
    change Real.exp sMax * (C * ENNReal.ofReal (Real.exp (-a * r ^ 2 / s))).toReal ≤ θ₀ / r ^ 3 / 2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      show θ₀ / r ^ 3 / 2 = θ₀ / 2 / r ^ 3 by ring]
    apply (le_div_iff₀ (by positivity : 0 < r ^ 3)).mpr
    calc
      _ = (Real.exp sMax * C.toReal) * (r ^ 3 * Real.exp (-a * r ^ 2 / s)) := by ring
      _ ≤ (Real.exp sMax * C.toReal) * (r ^ 3 * Real.exp (-(a / sMax) * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity))
          (by positivity)
      _ ≤ _ := h.le
  have hCharge := coldNativeUpperDegreeCharge hs.le hμ hsHigh (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
    hChargeSmall
  have hHeatBound (x y : Torus b.side) : freeTorusHeatKernel b.side (s + s) x y ≤ ENNReal.ofReal M := by
    have hTime : s + s ≤ b.side.val ^ 2 := (by linarith only [hsHigh] : s + s ≤ 2 * sMax).trans hSide
    refine (hHeat b.side (add_pos hs hs) hTime x y).trans (ENNReal.ofReal_le_ofReal ?_)
    apply (mul_le_of_le_one_right (div_nonneg hH (by positivity))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
    exact div_le_div_of_nonneg_left hH (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith only [hsLow])) _)
  have hBudget :
      let G := D₀ * ((S.card : ℝ) * (6 * r) ^ 3)
      θ * M * G + 2 * (θ * M) * (θ * G) + 2 * Real.exp 1 * (2 * θ * D₀) *
        (mass * ((S.card : ℝ) * r ^ 3)) ≤ (S.card : ℝ) * 1 := by
    intro G
    have hRing : 2 * (θ * M) * (θ * G) ≤ θ * M * G := by
      nlinarith only [mul_le_mul_of_nonneg_right hθHalf
        (show 0 ≤ 2 * (θ * M * G) by dsimp only [G]; positivity)]
    have hCancel : θ * r ^ 3 = θ₀ := div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')
    calc
      _ ≤ 2 * (θ * M * G) + 2 * Real.exp 1 * (2 * θ * D₀) * (mass * ((S.card : ℝ) * r ^ 3)) := by
        linarith only [hRing]
      _ = (S.card : ℝ) * ((θ * r ^ 3) * J) := by dsimp only [G, J]; ring
      _ ≤ _ := by rw [hCancel]; exact mul_le_mul_of_nonneg_left hθJ (Nat.cast_nonneg _)
  have hDeg := coldNativeUpperSiteDegreeBounds_of_shiftedCut b v T S hs
    (half_lt_self (inv_pos.mpr T.property)) hs hc hsMax hs hr
    (hsHigh.trans (le_mul_of_one_le_right hsMax.le (one_le_pow₀ hr₁)))
    2 μ q hθ.le hθHalf hM hCharge hHeatBound hZ hBath
    (fun j hj ↦ hSparse.2 j hj (2 * θ * D₀) ⟨by positivity, hθCut⟩) hBudget
  let α : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have hA : MeasurableSet A := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hD := measurableSet_warmMarkQuarterUnion b.side S
  have hE : MeasurableSet E := measurableSet_canonicalProbeEscapeEvent b.side hD hA
  have hF : Measurable (E.indicator (1 : ConfigurationPath 1 b.side → ℝ)) := measurable_const.indicator hE
  have hψ : Measurable ψ := measurable_coldCoverGaussianProfile _ _ _ _ _
  have hMoment := lintegral_canonicalMarkedWarmHalf_expScore_le_of_localizedKernel b v T α
    hF (indicator_nonneg (fun _ _ ↦ zero_le_one)) s hψ q ((S.card : ℝ) * 1)
    (hBridge b hs hm S) hDeg
  intro i
  have hTail := measure_canonicalLoop_probeEscapeTail_of_moment b v T hD hA i
    (S.card * ⌊unmarked * r ^ 3 / 2⌋₊) hMoment
  refine hTail.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hLarge : 1 + Real.log 2 ≤ unmarked * r / 8 := by
    have h := (div_le_iff₀ hu).mp ((le_max_right r₀ _).trans ((le_max_right (1 : ℝ) _).trans hrMin))
    linarith only [h]
  have hr3 : r ≤ r ^ 3 := by simpa using (pow_le_pow_right₀ hr₁ (by decide : 1 ≤ 3))
  have hFloor : 1 + Real.log 2 + unmarked * r / 8 ≤ (⌊unmarked * r ^ 3 / 2⌋₊ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hr3 hu.le
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [h, hLarge, hlog, Nat.lt_floor_add_one (unmarked * r ^ 3 / 2)]
  have hCard : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hL := mul_le_mul_of_nonneg_left hFloor (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
  dsimp only [r] at hL ⊢
  push_cast
  nlinarith only [hL, mul_le_mul_of_nonneg_right hCard (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

set_option maxHeartbeats 1800000 in
/-- The nominal, dilute, and thermodynamic limits supply the compact
clock, sector positivity, and large-mesh conditions of the escape rate. -/
theorem eventually_warmRoundedHalfEscapeBound_of_shiftedCut
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain mass cut unmarked : ℝ}
    (hMass : 0 ≤ mass) (hCut : 0 < cut) (hu : 0 < unmarked)
    {coarseMultiplier : ℝ}
    (hSparse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S) coarseMultiplier) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedHalfEscapeBound unmarked (unmarked / 8) b w τ S) coarseMultiplier := by
  let s₀ := (idealTemperature 1 * θ)⁻¹ / 2
  let sMin := s₀ / 2
  let sMax := 2 * s₀
  have hs₀ : 0 < s₀ := div_pos (inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)) (by norm_num)
  have hsMin : 0 < sMin := div_pos hs₀ (by norm_num)
  have hLow : sMin < s₀ := by dsimp only [sMin]; linarith only [hs₀]
  have hHigh : s₀ < sMax := by dsimp only [sMax]; linarith only [hs₀]
  obtain ⟨rMin, hEscape⟩ :=
    exists_warmRoundedHalfEscapeBound_of_shiftedCut hsMin (hLow.le.trans hHigh.le) (gain := gain) hMass hCut hu
  let w (i : ℕ) := v.densityDilation (hρ i)
  let μ (i : ℕ) := 108 / rescaledKineticCoefficient * (w i).scatteringLength
  have hμ : Tendsto μ atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [μ, w, Interaction.scatteringLength_densityDilation, Function.comp_def, zero_mul, mul_zero] using
      (h.mul_const v.scatteringLength).const_mul (108 / rescaledKineticCoefficient)
  have hβ := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1.div_const 2
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  unfold EventuallyColdRoundedWitnesses at hSparse ⊢
  filter_upwards [hSparse, eventually_ge_atTop rMin] with nominal hnSparse hnMin
  filter_upwards [hnSparse, hPart, hμ.eventually_lt_const zero_lt_one,
    hβ.eventually_const_lt hLow, hβ.eventually_lt_const hHigh] with i hiSparse hiPart hiμ hiLow hiHigh
  have hSides := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiSparse, hiPart, hSides.eventually_ge_atTop (Real.sqrt (2 * sMax))]
    with box hbSparse hbPart hbSide
  intro b W τ K mesh m r n L V hV hValid
  let S := subperiodWitnessSites V hValid
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hRound : nominal ≤ r := by
    change nominal ≤ torusMeshWidth b.side mesh.siteCount
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.1
  have hSide : 2 * sMax ≤ b.side.val ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 2 * sMax by positivity [hHigh.trans_le' hs₀.le])]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbSide 2
  have hZ : 0 < interactionPartitionFunction b W τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hBath (j : ℕ) (hj : j ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles j) W τ := by
    have h := (hbPart (b.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  have hS : S.Nonempty := Finset.card_pos.mp (by
    rw [card_subperiodWitnessSites]
    exact Finset.card_pos.mpr hV.1)
  exact hEscape b W τ hiLow.le hiHigh.le hSide hiμ.le hZ hBath hm (hnMin.trans hRound) S hS
    (hbSparse mesh V hV hValid)

/-- The physical canonical quota is available from the attractive sparse
cut and the repulsive quarter pressure on the same balanced witnesses. -/
theorem eventually_warmRoundedCanonicalMarkShortage_of_shiftedCut
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ : ℝ} (hζ : ζ < 1)
    {gain mass cut margin strength unmarked : ℝ}
    (hMass : 0 ≤ mass) (hCut : 0 < cut) (hMargin : 0 < margin) (hStrength : 0 < strength)
    (hu : 0 < unmarked) (hu₁ : unmarked ≤ 1) (huMargin : unmarked ≤ margin / 256)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 8)) {p : ℝ≥0∞} (hp : 0 < p)
    {coarseMultiplier : ℝ}
    (hSparse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S) coarseMultiplier)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S) coarseMultiplier) :
    ∀ᶠ t₀ : ℝ in 𝓝[>] 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ K _ _ S ↦ WarmRoundedCanonicalMarkShortage unmarked t₀ η hη p b w τ K S) coarseMultiplier :=
  eventually_warmRoundedCanonicalMarkShortage v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hCut hMargin hStrength
    hu hu₁ huMargin (div_pos hu (by norm_num)) η hη hp hSparse hQuarter
    (eventually_warmRoundedHalfEscapeBound_of_shiftedCut v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ
      hMass hCut hu hSparse)

end
end BoseEinstein
