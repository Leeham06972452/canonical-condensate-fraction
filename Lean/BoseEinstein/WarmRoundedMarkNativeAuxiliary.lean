import BoseEinstein.WarmRoundedEscapePressure
import BoseEinstein.WarmRoundedMarkRouteColor

/-! The physical warm mark estimate with the manuscript's clocks and native input. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment
open scoped Classical ENNReal Topology

noncomputable section

/-- The output of the closed-quarter insertion estimate uses exactly
the probe in the warm mark bound. -/
theorem warmRoundedNegativeQuarterBound_of_closedPressure
    (b : Box) (w : Interaction) (τ : Temperature) {m : ℕ} (hm : 0 < m) (S : Finset (Child m))
    (thermal margin strength : ℝ) :
    let r := torusMeshWidth b.side m
    let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
    canonicalStaticFieldPressure b w τ (D.indicator 1) (-(strength / r ^ 2)) ≤
      -(strength / r ^ 2) * ((thermal + margin) * ((S.card : ℝ) * (r / 4) ^ 3)) →
    WarmRoundedNegativeQuarterBound thermal margin strength b w τ S := by
  intro r D h
  change _ ≤ -(strength / r ^ 2) *
    ((thermal + margin) * (volume : Measure (Torus b.side)).real (warmMarkQuarterUnion b.side S))
  rw [measureReal_warmMarkQuarterUnion b.side hm S]
  exact h

/-- Positive scalar conversion from the manuscript's mark clock to the
physical heat clock preserves the small positive time limit. -/
theorem tendsto_warmNativeMarkClock : Tendsto (fun t : ℝ ↦ t * rescaledKineticCoefficient)
    (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine ⟨?_, hPos.mono (fun t ht ↦ mul_pos ht rescaledKineticCoefficient_pos)⟩
  have hId : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul] using hId.mul_const rescaledKineticCoefficient

/-- The manuscript healing cutoff fits the marks at every mesh in the
same nominal, dilute, and thermodynamic ordering. -/
theorem eventually_warmRoundedMarkHealingCutoff_admissible
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {t₀ ξ : ℝ} (ht₀ : 0 < t₀) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 2) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let K := densityDilationHealingLength v (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let β := scaledInverseTemperature (ρ i) (T i)
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * K) nominal b.side.val,
        let r := torusMeshWidth b.side mesh.siteCount
        let k := ⌊t₀ * r ^ 2 / β⌋₊
        let Q := 2 * ⌊ξ * K ^ 2 / β⌋₊
        halfPieces k ≤ Q ∧ (Q : ℝ) * τ.val⁻¹ ≤ 4 * K ^ 2 := by
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let B := 2 * β₀
  let d := Real.sqrt (3 * t₀ / ξ)
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hB : 0 < B := mul_pos (by norm_num) hβ₀
  have hβ := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hβMax := hβ.eventually_lt_const (show β₀ < B by dsimp only [B]; linarith only [hβ₀])
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  filter_upwards [eventually_ge_atTop (max 1 (Real.sqrt (B / t₀)))] with nominal hn
  let rMax := (base : ℝ) * nominal
  filter_upwards [hβMax, hK.eventually_ge_atTop (d * rMax)] with i hiβ hiK
  filter_upwards with box
  intro b K τ β mesh r k Q
  have hRound : r ∈ Ico nominal rMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal rMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans (hn.trans hRound.1))
  have hPeriod : β ≤ t₀ * r ^ 2 := calc
    _ ≤ B := hiβ.le
    _ = t₀ * (Real.sqrt (B / t₀)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ ht₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans
      (hn.trans hRound.1)) _) ht₀.le
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hRadius : d * r ≤ K := (mul_le_mul_of_nonneg_left hRound.2.le hd).trans hiK
  have hScale : 3 * t₀ * r ^ 2 ≤ ξ * K ^ 2 := calc
    _ = ξ * (d * r) ^ 2 := by
      rw [mul_pow, show d ^ 2 = 3 * t₀ / ξ from Real.sq_sqrt (by positivity)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd hr.le) hRadius _) hξ.le
  exact warmRoundedMarkHealingCutoff_admissible (hρ i) (T i) ht₀ hPeriod hξ.le hξ₁ hScale

/-- The native auxiliary exchange supplies the common sparse tilt used by
the mark shortage. The bound uses the manuscript's small mark clock. -/
theorem exists_ordered_warmMarkShortage_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D)
    {margin strength unmarked : ℝ} (hMargin : 0 < margin) (hStrength : 0 < strength)
    (hu : 0 < unmarked) (hu₁ : unmarked ≤ 1) (huMargin : unmarked ≤ margin / 256)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 8)) {p : ℝ≥0∞} (hp : 0 < p)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S)) :
    ∃ l₀ gain : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) →
        ∀ᶠ t₀ : ℝ in 𝓝[>] 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ K _ _ S ↦ WarmRoundedCanonicalMarkShortage unmarked
            (t₀ * rescaledKineticCoefficient) η hη p b w τ K S)) := by
  obtain ⟨l₀, gain, mass, cut, hl₀, hl₁, hGain, hMass, hCut, hInput⟩ :=
    exists_ordered_warmSparseCutBound_of_nativeAuxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hζ₁ hD
  refine ⟨l₀, gain, hl₀, hl₁, hGain, fun hNative ↦ ?_⟩
  exact tendsto_warmNativeMarkClock.eventually
    (eventually_warmRoundedCanonicalMarkShortage_of_shiftedCut v ρ T hρ hρ₀ hθ hθ₁ hWarm
      hBase hζ₁ hMass hCut hMargin hStrength hu hu₁ huMargin η hη hp (hInput hNative) hQuarter)

end
end BoseEinstein
