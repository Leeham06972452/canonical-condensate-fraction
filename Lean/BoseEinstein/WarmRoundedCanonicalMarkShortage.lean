import BoseEinstein.WarmRoundedMarkShortageComposition

/-! The joint warm mark shortage in the nominal, dilute, and thermodynamic limits. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The repulsive field on the actual rounded quarter-probe union. -/
def WarmRoundedNegativeQuarterBound (thermal margin strength : ℝ)
    (b : Box) (w : Interaction) (τ : Temperature) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let D := warmMarkQuarterUnion b.side S
  canonicalStaticFieldPressure b w τ (D.indicator 1) (-(strength / r ^ 2)) ≤
    -(strength / r ^ 2) * ((thermal + margin) * (volume : Measure (Torus b.side)).real D)

/-- The loss of paths reaching the quarter probe and escaping the half-core
union during a chronological half. -/
def WarmRoundedHalfEscapeBound (unmarked rate : ℝ)
    (b : Box) (w : Interaction) (τ : Temperature) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let D := warmMarkQuarterUnion b.side S
  let A := ⋃ j ∈ S, warmMarkHalfCore b.side j
  ∀ i : Bool, canonicalLoopMeasure b w τ {p | S.card * ⌊unmarked * r ^ 3 / 2⌋₊ ≤
    (canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b τ i p)).card} ≤
    ENNReal.ofReal (Real.exp (-((S.card : ℝ) * (rate * r))))

/-- The route's raw candidate shortage on the actual terminal half-cubes. -/
def WarmRoundedCanonicalMarkShortage (unmarked t₀ η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 8))
    (p : ℝ≥0∞) (b : Box) (w : Interaction) (τ : Temperature) (K : ℝ)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let k := ⌊t₀ * r ^ 2 / τ.val⁻¹⌋₊
  let α := warmRoundedRouteMarkRate η ⟨hη.1, hη.2.trans (by norm_num)⟩ k
  let quota := warmRoundedMarkQuota unmarked α r
  0 < quota ∧ quota ≤ ⌈r ^ 3⌉₊ ∧
    ∀ Q : ℕ, halfPieces k ≤ Q → (Q : ℝ) * τ.val⁻¹ ≤ 4 * K ^ 2 →
      canonicalMarkedLoopMeasure b w τ α {ω | ∀ j ∈ S,
        ((canonicalTerminalShortDiameterEligibleLabels b τ (torusTerminalCube b.side j (1 / 4)
          (fun _ ↦ (0 : Fin 1))) Q k (r / 8) ω).card : ℝ≥0∞) < (quota : ℝ≥0∞)} ≤ p ^ S.card

private theorem warmHealing_eq_rpow (v : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    densityDilationHealingLength v hρ = (v.densityDilation hρ).scatteringLength ^ (-(1 / 2 : ℝ)) := by
  rw [densityDilationHealingLength, Real.sqrt_eq_rpow,
    Real.rpow_neg (v.densityDilation hρ).scatteringLength_pos.le]

set_option maxHeartbeats 3800000 in
/-- Exact native short-cycle and diameter estimates give an arbitrarily
small joint quota-failure base, uniformly over every balanced witness and
every cutoff in the admissible clock range. The quarter pressure and
simultaneous half-escape bounds use the original physical laws. -/
theorem eventually_warmRoundedCanonicalMarkShortage
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ : ℝ} (hζ : ζ < 1)
    {gain mass cut margin strength unmarked escapeRate : ℝ}
    (hCut : 0 < cut) (hMargin : 0 < margin) (hStrength : 0 < strength)
    (hu : 0 < unmarked) (hu₁ : unmarked ≤ 1) (huMargin : unmarked ≤ margin / 256)
    (hEscapeRate : 0 < escapeRate) (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 8))
    {p : ℝ≥0∞} (hp : 0 < p)
    {coarseMultiplier : ℝ}
    (hSparse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S) coarseMultiplier)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S) coarseMultiplier)
    (hEscape : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedHalfEscapeBound unmarked escapeRate b w τ S) coarseMultiplier) :
    ∀ᶠ t₀ : ℝ in 𝓝[>] 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ K _ _ S ↦ WarmRoundedCanonicalMarkShortage unmarked t₀ η hη p b w τ K S) coarseMultiplier := by
  let M := 108 / rescaledKineticCoefficient
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  obtain ⟨shortStrength, hs, hShort⟩ :=
    exists_eventually_scaledWarmShortProbeMoment v ρ T hρ hρ₀ hθ hθ₁ hWarm
      (C := 54) (by norm_num) hζ 1 hM (show 0 < margin / 8 by positivity)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDia := eventually_warmRoundedDiameterCoefficient_small v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ
    hCut (loss := unmarked / 640 * Real.log 2) (charge := Real.log 2 / 4)
    (mul_pos (div_pos hu (by norm_num)) hLog) (div_pos hLog (by norm_num)) hSparse
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  let β₀ := (idealTemperature 1 * θ)⁻¹
  have hβ₀ : 0 < β₀ := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  let βmin := β₀ / 2
  let βmax := 2 * β₀
  have hβmin : 0 < βmin := div_pos hβ₀ (by norm_num)
  let supply := η * βmin * unmarked / 3
  have hSupply : 0 < supply := div_pos (mul_pos (mul_pos hη.1 hβmin) hu) (by norm_num)
  let q₁ := min (strength * βmin * margin / 128) (shortStrength * βmin * margin / 512)
  let q₂ := min (supply / 160) (supply / 320 * Real.log 2)
  let q := min escapeRate (min q₁ q₂)
  have hq : 0 < q := lt_min hEscapeRate (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (mul_pos (by positivity) hLog)))
  have hq₁ : q ≤ q₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hq₂ : q ≤ q₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hβ := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hβLow := hβ.eventually_const_lt (show βmin < β₀ by dsimp only [βmin]; linarith only [hβ₀])
  have hβHigh := hβ.eventually_lt_const (show β₀ < βmax by dsimp only [βmax]; linarith only [hβ₀])
  have hTail : ∀ᶠ nominal : ℝ in atTop, ENNReal.ofReal (6 * Real.exp (-(q * nominal))) < p := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hq)
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul 6)
    exact (tendsto_order.1 (by simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def, id_eq] using ht)).2 p hp
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hDia, hPos, hSmall] with t₀ htDia ht₀ ht₁
  unfold EventuallyColdRoundedWitnesses at htDia hQuarter hEscape ⊢
  filter_upwards [htDia, hQuarter, hEscape, hTail, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 / unmarked), eventually_ge_atTop (160 / supply),
    eventually_ge_atTop (Real.sqrt (βmax / t₀))]
    with nominal hd hnQuarter hnEscape hnTail hn₁ hnWidth hnSupply hnClock
  let rMax := (base : ℝ) * nominal
  filter_upwards [hd, hnQuarter, hnEscape, hShort, hPart, hβLow, hβHigh,
    hHealing.eventually_ge_atTop rMax]
    with i hiDia hiQuarter hiEscape hiShort hiPart hiβlow hiβhigh hiHealing
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_const_lt
    (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [hiDia, hiQuarter, hiEscape, hiShort, hiPart, hDensity,
    hSide.eventually_gt_atTop (4 * densityDilationHealingLength v (hρ i))]
    with box hbDia hbQuarter hbEscape hbShort hbPart hbDensity hbSide
  intro b w τ K mesh m r n L V hV hValid
  let μ := M * w.scatteringLength
  let S := subperiodWitnessSites V hValid
  let k := ⌊t₀ * r ^ 2 / τ.val⁻¹⌋₊
  let η₁ : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hη.2.trans (by norm_num)⟩
  let α := warmRoundedRouteMarkRate η η₁ k
  let D := warmMarkQuarterUnion b.side S
  let width := unmarked * r ^ 3
  let field := strength / (τ.val * r ^ 2)
  let fieldShort := shortStrength / (τ.val * r ^ 2)
  let scale := (volume : Measure (Torus b.side)).real D
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : r ∈ Ico nominal rMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal rMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr₁ : 1 ≤ r := hn₁.trans hRound.1
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hrK : r ≤ K := hRound.2.le.trans hiHealing
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [card_subperiodWitnessSites]
    exact Finset.card_pos.mpr hV.1
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hPeriod : τ.val⁻¹ ≤ t₀ * r ^ 2 := calc
    _ ≤ βmax := hiβhigh.le
    _ = t₀ * (Real.sqrt (βmax / t₀)) ^ 2 := by
      rw [Real.sq_sqrt (by dsimp only [βmax]; positivity), mul_div_cancel₀ _ ht₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hnClock.trans hRound.1) _) ht₀.le
  have hDuration : (halfPieces k : ℝ) * τ.val⁻¹ ≤ 3 * t₀ * r ^ 2 :=
    (wholePeriodSegmentDuration_floor_bounds τ ht₀ hPeriod).2
  have hP : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  have hMark : (α : ℝ) * (halfPieces k : ℝ) = η := div_mul_cancel₀ _ hP.ne'
  have hMarked : supply * r ≤ (α : ℝ) * width := by
    have hβr : (halfPieces k : ℝ) * βmin ≤ 3 * r ^ 2 :=
      (mul_le_mul_of_nonneg_left hiβlow.le hP.le).trans
        (hDuration.trans (by nlinarith only [mul_le_mul_of_nonneg_right ht₁ (sq_nonneg r)]))
    have hMul := mul_le_mul_of_nonneg_left hβr α.property.1
    rw [← mul_assoc, hMark] at hMul
    calc
      _ = (η * βmin) * (unmarked * r / 3) := by dsimp only [supply]; ring
      _ ≤ ((α : ℝ) * (3 * r ^ 2)) * (unmarked * r / 3) := mul_le_mul_of_nonneg_right hMul (by positivity)
      _ = _ := by dsimp only [width]; ring
  have hWidth : 4 ≤ width := calc
    _ ≤ r * unmarked := (div_le_iff₀ hu).mp (hnWidth.trans hRound.1)
    _ = unmarked * r := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using (pow_le_pow_right₀ hr₁ (by decide : 1 ≤ 3))) hu.le
  have hWidthα : 160 ≤ (α : ℝ) * width := by
    have h := (div_le_iff₀ hSupply).mp (hnSupply.trans hRound.1)
    rw [mul_comm] at h
    exact h.trans hMarked
  have hField := warmShortProbe_field_bounds τ hr hStrength.le (le_refl strength)
  have hFieldShort := warmShortProbe_field_bounds τ hr hs.le (le_refl shortStrength)
  have hFieldEq (g : ℝ) : g / (τ.val * r ^ 2) * τ.val = g / r ^ 2 := by
    field_simp [τ.property.ne', hr.ne']
  have hFieldScale (g : ℝ) :
      g / (τ.val * r ^ 2) * scale = (S.card : ℝ) * r * (g * τ.val⁻¹ / 64) := by
    rw [show scale = (S.card : ℝ) * (r / 4) ^ 3 from measureReal_warmMarkQuarterUnion b.side hm S]
    field_simp [τ.property.ne', hr.ne']
    ring
  have hRate (g d : ℝ) (hg : 0 ≤ g) (hd : 0 < d)
      (hqg : q ≤ g * βmin * margin / (64 * d)) :
      (S.card : ℝ) * (q * r) ≤ g / (τ.val * r ^ 2) * (margin * scale / d) := by
    rw [show g / (τ.val * r ^ 2) * (margin * scale / d) =
      (g / (τ.val * r ^ 2) * scale) * (margin / d) by ring, hFieldScale]
    have hβ' : g * βmin * margin / (64 * d) ≤ g * τ.val⁻¹ * margin / (64 * d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hiβlow.le hg)
        hMargin.le) (by positivity)
    calc
      _ = ((S.card : ℝ) * r) * q := by ring
      _ ≤ ((S.card : ℝ) * r) * (g * τ.val⁻¹ * margin / (64 * d)) :=
        mul_le_mul_of_nonneg_left (hqg.trans hβ') (by positivity)
      _ = _ := by ring
  have hRateLong : (S.card : ℝ) * (q * r) ≤ field * (margin * scale / 2) :=
    hRate strength 2 hStrength.le (by norm_num) (by norm_num; exact hq₁.trans (min_le_left _ _))
  have hRateShort : (S.card : ℝ) * (q * r) ≤ fieldShort * (margin * scale / 8) :=
    hRate shortStrength 8 hs.le (by norm_num) (by norm_num; exact hq₁.trans (min_le_right _ _))
  have hRateMark : q * r ≤ (α : ℝ) * width / 160 := calc
    _ ≤ (supply / 160) * r := mul_le_mul_of_nonneg_right (hq₂.trans (min_le_left _ _)) hr.le
    _ = supply * r / 160 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hMarked (by norm_num)
  have hRateDia : q * r ≤ (α : ℝ) * width / 320 * Real.log 2 := calc
    _ ≤ (supply / 320 * Real.log 2) * r := mul_le_mul_of_nonneg_right (hq₂.trans (min_le_right _ _)) hr.le
    _ = supply * r / 320 * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMarked (by norm_num)) hLog.le
  have hPressure : canonicalStaticFieldPressure b w τ (D.indicator 1) (-field * τ.val) ≤
      τ.val * (-field * ((θ ^ (3 / 2 : ℝ) + margin) * scale)) := by
    have hp := hbQuarter mesh V hV hValid
    change canonicalStaticFieldPressure b w τ (D.indicator 1) (-(strength / r ^ 2)) ≤
      -(strength / r ^ 2) * ((θ ^ (3 / 2 : ℝ) + margin) * scale) at hp
    rwa [neg_mul, show field * τ.val = strength / r ^ 2 from hFieldEq strength,
      show τ.val * (-field * ((θ ^ (3 / 2 : ℝ) + margin) * scale)) =
        -(field * τ.val) * ((θ ^ (3 / 2 : ℝ) + margin) * scale) by ring, hFieldEq strength]
  have hEscape' (i : Bool) :=
    (hbEscape mesh V hV hValid i).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left escapeRate (min q₁ q₂)) hr.le)
          (Nat.cast_nonneg S.card)))))
  have hQuota : 0 < warmRoundedMarkQuota unmarked α r := by
    rw [warmRoundedMarkQuota, Nat.ceil_pos]
    change 0 < (α : ℝ) * width / 160
    linarith only [hWidthα]
  have hQuotaCeil : warmRoundedMarkQuota unmarked α r ≤ ⌈r ^ 3⌉₊ := by
    apply Nat.ceil_mono
    have h₁ := mul_le_of_le_one_left (pow_nonneg hr.le 3) hu₁
    have h₂ := mul_le_of_le_one_left (mul_nonneg hu.le (pow_nonneg hr.le 3)) α.property.2
    linarith only [h₁, h₂, pow_nonneg hr.le 3]
  refine ⟨hQuota, hQuotaCeil, fun Q hQ hClock ↦ ?_⟩
  have hK : μ * K ^ 2 ≤ M := by
    have hKeq : K = w.scatteringLength ^ (-(1 / 2 : ℝ)) := warmHealing_eq_rpow v (hρ i)
    have h := warmShortProbeRemovalSlope_mul_sq_le_of_healing w (hr.le.trans hrK)
      (show K ≤ 1 * w.scatteringLength ^ (-(1 / 2 : ℝ)) by rw [one_mul, hKeq])
    simpa only [one_pow, mul_one] using h
  let z (i : S) := torusMeshCenter b.side i.val
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hCover (x : Torus b.side) (hx : x ∈ D) : ∃ i : S, torusDistance b.side (z i) x ≤ 1 * r := by
    obtain ⟨j, hj, hNear⟩ := warmMarkQuarterUnion_cover b.side hm S hx
    exact ⟨⟨j, hj⟩, by simpa only [one_mul] using hNear⟩
  have hShortRate := hbShort z (measurableSet_warmMarkQuarterUnion b.side S) hr hrK hbSide
    hGrowth hCover hK Q hClock hFieldShort.1 hFieldShort.2
  have hTest := measure_warmRoundedMarkShortage_le_of_rates b w τ hm S hS hbDensity.le hZ Q k hQ η hη
    hu₁ huMargin hField.1 hFieldShort.1 hWidth hWidthα hRateLong hRateShort hRateMark hRateDia hPressure
    (by simpa only [one_mul] using hShortRate) hEscape'
    (fun l hl ↦ hbDia mesh V hV hValid η η₁ Q l hQ hl)
  simp_rw [warmMarkHalfCore_eq_terminalCube] at hTest
  refine hTest.trans (pow_le_pow_left' ((ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left hRound.1 hq.le))) (by norm_num)).trans hnTail.le) _)

end
end BoseEinstein
