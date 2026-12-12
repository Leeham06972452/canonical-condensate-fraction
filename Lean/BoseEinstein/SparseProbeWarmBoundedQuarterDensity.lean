import BoseEinstein.SparseProbeWarmBoundedQuarterMean
import BoseEinstein.SparseProbeRetainedSupply

/-! The physical many-period long-root contribution yields active quarter density. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

set_option maxHeartbeats 1700000 in
/-- A lower long-root mean on the disjoint half-open targets contributes to
the physical closed quarter-field density in the same maximizing sector. -/
theorem sparseProbeQuarterActiveDensity_of_longRootMean (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε) (μ density : ℝ)
    (j : Fin (b.particles + 1)) (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) (k : ℕ) :
    let B := b.withParticles j
    let w := sparseProbeQuarterField b.side S ε
    let r := torusMeshWidth b.side m
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    ENNReal.ofReal (density * (S.card : ℝ) * (r / 4) ^ 3) ≤
      (∫⁻ p, ((canonicalTerminalLongLabels B (sparseProbeRegion b.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞)
        ∂canonicalStaticFieldTiltedLaw B v T w (-1)) →
    sparseProbeQuarterActiveDensity b v T S ε μ density := by
  intro B w r hActive hMean
  let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
  let f := D.indicator (fun _ ↦ (1 : ℝ))
  let s := ε / r ^ 2
  let η := canonicalStaticFieldTiltedLaw B v T w (-1)
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hwM (x : Torus b.side) : |w x| ≤ ε / r ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg b.side S hε x)).le.trans (sparseProbeQuarterField_le b.side S hε x)
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hRatio (i : Fin (b.particles + 1)) :
      staticFieldSectorRatio b v T w (-1) μ i = staticFieldSectorRatio b v T f (-s) μ i := by
    unfold staticFieldSectorRatio
    rw [show w = fun x ↦ -(-s) * f x from by rw [neg_neg]; exact sparseProbeQuarterField_eq_mul_indicator b.side S ε,
      canonicalStaticFieldLoopMeasure_scale]
  have hMax : staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldMaxSectorRatio b v T f (-s) μ := by
    simp only [staticFieldMaxSectorRatio, hRatio]
  refine ⟨j, hMax.symm.trans (hActive.trans (hRatio j)), ?_⟩
  let _ : IsProbabilityMeasure (canonicalLoopMeasure B v T) := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure B v T)
    (measurable_canonicalStaticFieldOccupation B T hw) (abs_canonicalStaticFieldOccupation_le B T hwM) _
  let count (p : CanonicalLoopSample B) := canonicalTerminalCount B D (fun _ ↦ univ) p
  have hCount (p : CanonicalLoopSample B) : 0 ≤ count p :=
    Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) p
  have hDisc := sparseProbeQuarterRegion_subset_coldProbeHalfRegion b.side hm S
  have hLe (p : CanonicalLoopSample B) :
      ((canonicalTerminalLongLabels B (sparseProbeRegion b.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞) ≤
        ENNReal.ofReal (count p) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [canonicalTerminalLongLabels_card_eq]
    unfold count canonicalTerminalCount
    apply Finset.sum_le_sum
    intro i _
    apply indicator_le_indicator_of_subset _ (fun _ ↦ zero_le_one)
    intro z hz
    exact ⟨hDisc hz.1, mem_univ _⟩
  have hBound := hMean.trans (lintegral_mono hLe)
  have hInt := canonicalTerminalCount_integrable B D hD (fun _ ↦ univ) η
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hCount)] at hBound
  have hReal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hCount)).mp hBound
  have hRead := integral_canonicalTerminalCount_tilted_eq_cutDensity B v T hZj hw hwM (-1) hD
  rw [canonicalStaticFieldCutOneBodyDensity_quarterField_eq B v T S ε] at hRead
  have hTerm : (∫ x, f x * (canonicalStaticFieldCutOneBodyDensity B v T f (-s) x).toReal) =
      ∫ x in D, (canonicalStaticFieldCutOneBodyDensity B v T f (-s) x).toReal := by
    rw [← integral_indicator hD]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ D <;> simp [f, hx]
  change density * volume.real D ≤ _
  rw [hTerm, ← hRead, show volume.real D = (S.card : ℝ) * (r / 4) ^ 3 from
    volume_real_coldProbeQuarterCells b.side hm S, ← mul_assoc]
  exact hReal

set_option maxHeartbeats 1600000 in
/-- A fixed retained supply and a centered contact budget at the coarse
scale give positive quarter-cell density on the many-period branch. -/
theorem exists_sparseProbeQuarterActiveDensity_bounded_of_manyPeriodContactBudget
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν c₀ c₁ δ : ℝ} (hν : ν < 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hδ : 0 < δ) :
    ∃ density ε₀ : ℝ, 0 < density ∧ 0 < ε₀ ∧
      ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
        {m : ℕ} (_hm : 0 < m) (S : Finset (Child m)) {ε μ K R : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      let r := torusMeshWidth b.side m
      let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let w := sparseProbeQuarterField b.side S ε
      r ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 → 0 < R → c₀ * R ^ 2 ≤ t →
      t ≤ c₁ * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      SparseTorusGrowth b.side (fun q : S ↦ torusMeshCenter b.side q.val) r K C ν →
      ∀ (j : Fin (b.particles + 1)),
      staticFieldMaxSectorRatio b (.bounded a) T w (-1) μ = staticFieldSectorRatio b (.bounded a) T w (-1) μ j →
      let B := b.withParticles j
      ∀ (old : WarmQuarterRootTest B m), (∀ q ∈ S, ∀ i σ, Measurable (old q i σ)) →
      (∀ q ∈ S, ∀ i σ p, old q i σ p ≤ 1) →
      (∀ q ∈ S, ∀ i σ, rootedCycleLength σ i ≤ halfPieces k → ∀ p, old q i σ p = 0) →
      (∀ q ∈ S, ∀ i σ (hσ : halfPieces k < rootedCycleLength σ i),
        let s := sparseWholePeriodStitch B T k σ i hσ
        let root := sparseWholePeriodActiveRoot B T k σ i hσ
        ∀ e : s.SparseRootExterior root,
          (∃ x ω, old q i σ (s.reconstruct (s.sparseRootInsert root e.1 x, (e.2, ω))) ≠ 0) →
          ∀ x ∈ sparseProbeCell B.side q (1 / 4), ∀ d, torusDistance B.side (s.sparseWholePeriodAnchor root e.1 d) x ≤ 4 * R) →
      let W := warmQuarterRootMean B (.bounded a) T k S w
      let base := (S.card : ℝ) * R ^ 3
      let vol := (r / 4) ^ 3
      ENNReal.ofReal (δ * base) ≤ W old →
      W (fun q i σ p ↦ ENNReal.ofReal (warmQuarterRootCenteredContactLoss B a T k q i σ p) * old q i σ p) ≤
        ENNReal.ofReal (δ / 4 * base * vol) →
      sparseProbeQuarterActiveDensity b (.bounded a) T S ε μ density := by
  obtain ⟨c, F, hc, hF, hGain⟩ := exists_warmBoundedQuarterLongMean_le_of_contactBudget hC hν hc₀ hc₁
  let density := c * δ / 2
  let ε₀ := (4 * (F + 1))⁻¹
  refine ⟨density, ε₀, by positivity, by positivity, ?_⟩
  intro b a T k m hm S ε μ K R hε hε₀ r t w hrK hSide hT hR hLo hHi hRoom hGrowth j hj
    B old hOld hOld₁ hShort hNear W base vol hSupply hContact
  refine sparseProbeQuarterActiveDensity_of_longRootMean b (.bounded a) T hm S hε μ density j
    (boundedPartitionFunction_pos B a T) k hj ?_
  refine le_trans ?_ (hGain B a T k hm S hε hrK hSide hT hR hLo hHi hRoom hGrowth old hOld hOld₁ hShort hNear)
  have hVol : 0 ≤ vol := by
    have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
    dsimp only [vol]
    positivity
  have hBase : 0 ≤ base := by dsimp only [base]; positivity
  have hE : F * ε ≤ 1 / 4 := by
    have hDen : 0 < 4 * (F + 1) := by positivity
    have h₁ : ε * (4 * (F + 1)) ≤ 1 := (le_div_iff₀ hDen).mp (by simpa only [one_div] using hε₀)
    nlinarith only [h₁, hε]
  let g := ENNReal.ofReal (c / R ^ 3)
  have hLower : ENNReal.ofReal ((c / R ^ 3) * ((3 / 4) * vol) * (δ * base)) ≤
      g * ENNReal.ofReal ((1 - F * ε) * vol) * W old := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith only [hE]) hVol))) hSupply
  have hUpper : g * W (fun q i σ p ↦ ENNReal.ofReal (warmQuarterRootCenteredContactLoss B a T k q i σ p) * old q i σ p) ≤
      ENNReal.ofReal ((c / R ^ 3) * (δ / 4 * base * vol)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hContact
  refine le_trans ?_ (tsub_le_tsub hLower hUpper)
  rw [← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change density * (S.card : ℝ) * vol ≤
    (c / R ^ 3) * (3 / 4 * vol) * (δ * base) - (c / R ^ 3) * (δ / 4 * base * vol)
  dsimp only [density, base]
  field_simp [hR.ne']
  exact le_of_eq (by ring)

end
end BoseEinstein
