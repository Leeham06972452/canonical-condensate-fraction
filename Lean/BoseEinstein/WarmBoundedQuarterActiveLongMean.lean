import BoseEinstein.SparseProbeWarmBoundedQuarterDensity
import BoseEinstein.WarmQuarterPhysicalPressureAndTail

/-! Bounded quarter replant retains an explicitly long contribution. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1600000 in
/-- A fixed retained supply and a centered contact budget give a lower mean
for the actual long roots on the half-open quarter probes. -/
theorem exists_warmBoundedQuarterActiveLongMean_of_contactBudget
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
      ENNReal.ofReal (density * (S.card : ℝ) * (r / 4) ^ 3) ≤
        (∫⁻ p, ((canonicalTerminalLongLabels B (sparseProbeRegion b.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞)
          ∂canonicalStaticFieldTiltedLaw B (.bounded a) T w (-1)) := by
  obtain ⟨c, F, hc, hF, hGain⟩ := exists_warmBoundedQuarterLongMean_le_of_contactBudget hC hν hc₀ hc₁
  let density := c * δ / 2
  let ε₀ := (4 * (F + 1))⁻¹
  refine ⟨density, ε₀, by positivity, by positivity, ?_⟩
  intro b a T k m hm S ε μ K R hε hε₀ r t w hrK hSide hT hR hLo hHi hRoom hGrowth j hj
    B old hOld hOld₁ hShort hNear W base vol hSupply hContact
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

