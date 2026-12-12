import BoseEinstein.WarmBoundedQuarterPhysicalLongPinSpeed
import BoseEinstein.SparseProbeWarmBoundedQuarterRelativeSupplyCap
import BoseEinstein.SparseProbeWarmContactScale

/-! The bounded long estimate on the native relative retained-root list. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 4400000 in
/-- The native relative roots supply the exact guarded lists for the bounded
replant. Their upper occupancy bound and geometric tests follow from their definition. -/
theorem exists_warmBoundedQuarterRelativeLongMean_of_pinSpeed
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν cβ δ A Mμ R₀ β₀ : ℝ} (hν : ν < 1)
    (hcβ : 0 < cβ) (hδ : 0 < δ) (hA : 0 ≤ A) (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) (M : ℕ) :
    ∃ Cself Cbath : ℝ, 0 ≤ Cself ∧ 0 ≤ Cbath ∧
    ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧ ∀ {buffer : ℝ}, 0 < buffer → ∃ K₂ : ℝ≥0∞, K₂ ≠ ∞ ∧
    ∀ {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ → ∃ quota ε₀ : ℝ, 0 < quota ∧ 0 < ε₀ ∧
    ∀ {Q : Type*} [Fintype Q] (full : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
      {m n j₀ : ℕ}, 0 < n → 0 < m → ∀ (hj₀ : j₀ + 1 ≤ full.particles) (coarse : Finset (Child n))
      (sites : coarse × Q ↪ Child m) {ε μ K u R rStay rClear clearance : ℝ},
    0 ≤ ε → ε ≤ ε₀ → μ ≤ Mμ →
    let S := Finset.univ.map sites
    let r := torusMeshWidth full.side m
    let H := torusMeshWidth full.side n
    let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let w := sparseProbeQuarterField full.side S ε
    r ≤ K → 4 * K < full.side.val → t ≤ 4 * K ^ 2 → 1 ≤ H → c₀ * H ^ 2 ≤ t →
    t ≤ c₁ * H ^ 2 → t + t ≤ full.side.val ^ 2 →
    SparseTorusGrowth full.side (fun q : S ↦ torusMeshCenter full.side q.val) r K C ν →
    let j : Fin (full.particles + 1) := ⟨j₀ + 1, Nat.lt_succ_of_le hj₀⟩
    staticFieldMaxSectorRatio full (.bounded a) T w (-1) μ = staticFieldSectorRatio full (.bounded a) T w (-1) μ j →
    cβ ≤ T.val⁻¹ / 2 → (8 / Real.sqrt (2 * c₀)) * Real.sqrt (2 * t) ≤ t →
    β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ full.side.val ^ 2 → 0 < u → u ≤ 1 / 2 → u ^ 2 ≤ β₀ / 4 →
    8 * u ^ 2 ≤ T.val⁻¹ / 2 → 6 * H < full.side.val →
    a.range ≤ A * u → a.range ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + a.range ≤ 1 → 8 * H ≤ t →
    a.range + rStay + rClear ≤ 4 * clearance → R ≤ H →
    ∀ cutoff : Time, 0 < (cutoff : ℝ) →
    let start := (T.val⁻¹ / 2) * (cutoff : ℝ)
    start ≤ β₀ / 4 → buffer + u ^ 2 ≤ start →
    BoundedQuarterWideDensityCaps full a T S ε μ (6 * H) (fun i : coarse ↦ torusMeshCenter full.side i.val) A →
    (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
    let B := full.withParticles j
    let η := canonicalStaticFieldTiltedLaw B (.bounded a) T w (-1)
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin B.side i.val
    let roots := sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M
    let N := (coarse.card : ℝ) * H ^ 3
    ENNReal.ofReal (δ * N) ≤ (∑ i : coarse, ∫⁻ p, (roots i p.1 p.2.1).card ∂η) →
    sparseProbeWarmBathCoefficient Cbath A H u t start rStay rClear coarse.card M K₁ K₂ ≤
      ENNReal.ofReal (δ / 8 * N) →
    let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
    let self := ENNReal.ofReal (Cself * u * t) + ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail full.side.val (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀))
    self ≤ ENNReal.ofReal (δ / (8 * (125 * (M : ℝ) + 1))) →
    ENNReal.ofReal (quota * (S.card : ℝ) * (r / 4) ^ 3) ≤
      (∫⁻ p, ((canonicalTerminalLongLabels B (sparseProbeRegion full.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞) ∂η) := by
  let U : ℝ := 125 * (M : ℝ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  obtain ⟨Cself, Cbath, hCself, hCbath, K₁, hK₁, hPhysical⟩ :=
    exists_warmBoundedQuarterPhysicalLongMean_of_pinSpeed_and_periodLowerBound
      hC hν hcβ hδ hA hU hMμ hR₀ hβ₀ hβ₀₁
  refine ⟨Cself, Cbath, hCself, hCbath, K₁, hK₁, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₂, hK₂, hPhysical⟩ := hPhysical hBuffer
  refine ⟨K₂, hK₂, ?_⟩
  intro c₀ c₁ hc₀ hc₁
  obtain ⟨quota, ε₀, hQuota, hε₀, hPhysical⟩ := hPhysical hc₀ hc₁
  refine ⟨quota, ε₀, hQuota, hε₀, ?_⟩
  intro Q _ full a T k m n j₀ hn hm hj₀ coarse sites ε μ K u R rStay rClear clearance hε hε' hμ
    S r H t w hRK hSide hTime hH hLo hHi hRoom hGrowth j hActive hβ hPin hβ' hSideβ hu hSmall huβ
    hMicro hSideH hRange hRange' hStay hClear hStay' hSpeed hGap hR cutoff hCut start hStart hCutTime
    hWide hHome B η origin roots N hLower hE count self hSelf
  let old (i : coarse) (p : CanonicalLoopSample B) := roots i p.1 p.2.1
  have hSpec (i : coarse) (p : CanonicalLoopSample B) (r : Fin B.particles) (hr : r ∈ old i p) :=
    sparseProbeWarmRelativeCoarseRoots_guard B coarse origin k M i p r hR hr
  have hLong (i : coarse) (σ : Equiv.Perm (Fin B.particles)) (p : LabelledEndpoints B) (r : Fin B.particles)
      (hr : r ∈ roots i σ p) : halfPieces k < rootedCycleLength σ r :=
    (hSpec i (sparseProbeEndpointRecord B σ p) r hr).1
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / r ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)).trans_le (sparseProbeQuarterField_le full.side S hε x)
  let _ := isProbabilityMeasure_canonicalLoopMeasure B (.bounded a) T (boundedPartitionFunction_pos B a T)
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw _ (measurable_canonicalStaticFieldOccupation B T hw)
    (abs_canonicalStaticFieldOccupation_le B T hwAbs) _
  have hUpper := lintegral_sparseProbeWarmBoundedQuarter_relativeSupply_le B coarse k (clearance := clearance) M η hH hR
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  refine hPhysical full a T k hm hj₀ sites hε hε' hμ hRK hSide hTime hH₀ hLo hHi hRoom hGrowth hActive
    origin roots M (measurableSet_mem_sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M)
    hLong ?_ (by simpa only [Fintype.card_coe] using hLower) (by simpa only [Fintype.card_coe] using hUpper)
    hβ hPin hβ' hSideβ hu hSmall huβ hMicro hH hSideH hRange hRange' hStay hClear hStay' hSpeed
    cutoff hCut hStart hCutTime hWide ?_ ?_ ?_ ?_ hSelf
  · intro i root σ p hr hl s stitchRoot x hx d
    have hx' : x ∈ torusTrimmedMeshCell B.side (sites i) (3 / 8) := by
      simpa only [sparseProbeCell, show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num] using hx
    exact sparseProbeWarmRelativeCoarseRoots_stitchReach B T hn coarse origin k M i.1 σ p root hr hR hl x
      (hHome i.1 i.2 hx') d
  · exact fun i q x hx d ↦ sparseProbeWarmCoarseOrigin_target B.side i.val le_rfl (hHome i q hx) d
  · exact fun i p root hr d ↦ (hSpec i p root hr).2 d
  · exact fun p i root hr c d ↦ sparseProbeWarmRelativeCoarseRoots_pass B coarse origin k M i p root hr hGap c d
  · simpa only [Fintype.card_coe, sparseProbeWarmBathCoefficient] using hE

end
end BoseEinstein
