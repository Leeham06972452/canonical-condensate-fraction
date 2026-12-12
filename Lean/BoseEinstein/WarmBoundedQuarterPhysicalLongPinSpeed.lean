import BoseEinstein.WarmBoundedQuarterGroupedLongPinSpeed
import BoseEinstein.WarmBoundedQuarterFixedOffsetPositiveClock

/-! The physical centered density bound with a reach-independent self coefficient. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 3800000 in
/-- A positive half-open quarter long-root mean from a balanced assignment of roots satisfying
the physical clearance and occupancy conditions. The bath and self inputs
are numerical bounds on the two physical estimates. -/
theorem exists_warmBoundedQuarterPhysicalLongMean_of_pinSpeed_and_periodLowerBound
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν cβ δ A U Mμ R₀ β₀ : ℝ} (hν : ν < 1)
    (hcβ : 0 < cβ) (hδ : 0 < δ) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) :
    ∃ Cself Cbath : ℝ, 0 ≤ Cself ∧ 0 ≤ Cbath ∧
    ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧ ∀ {buffer : ℝ}, 0 < buffer → ∃ K₂ : ℝ≥0∞, K₂ ≠ ∞ ∧
    ∀ {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ → ∃ density ε₀ : ℝ, 0 < density ∧ 0 < ε₀ ∧
    ∀ {I Q : Type*} [Fintype I] [Fintype Q] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      (k : ℕ) {m j₀ : ℕ} (_hm : 0 < m) (hj₀ : j₀ + 1 ≤ full.particles)
      (sites : I × Q ↪ Child m) {ε μ K R H u rStay rClear : ℝ},
    0 ≤ ε → ε ≤ ε₀ → μ ≤ Mμ →
    let S := Finset.univ.map sites
    let r := torusMeshWidth full.side m
    let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let w := sparseProbeQuarterField full.side S ε
    r ≤ K → 4 * K < full.side.val → t ≤ 4 * K ^ 2 → 0 < R → c₀ * R ^ 2 ≤ t →
    t ≤ c₁ * R ^ 2 → t + t ≤ full.side.val ^ 2 →
    SparseTorusGrowth full.side (fun q : S ↦ torusMeshCenter full.side q.val) r K C ν →
    let j : Fin (full.particles + 1) := ⟨j₀ + 1, Nat.lt_succ_of_le hj₀⟩
    staticFieldMaxSectorRatio full (.bounded a) T w (-1) μ = staticFieldSectorRatio full (.bounded a) T w (-1) μ j →
    let B := full.withParticles j
    let η := canonicalStaticFieldTiltedLaw B (.bounded a) T w (-1)
    ∀ (origin : I → Fin 3 → ℝ)
      (roots : I → Equiv.Perm (Fin B.particles) → LabelledEndpoints B → Finset (Fin B.particles)) (M : ℕ),
    (∀ h σ i, MeasurableSet {p | i ∈ roots h σ p}) →
    (∀ h σ p i, i ∈ roots h σ p → halfPieces k < rootedCycleLength σ i) →
    (∀ h i σ (p : LabelledEndpoints B × WholePeriodPathArray B), i ∈ roots h.1 σ p.1 →
      ∀ hl : halfPieces k < rootedCycleLength σ i,
      let s := sparseWholePeriodStitch B T k σ i hl
      let root := sparseWholePeriodActiveRoot B T k σ i hl
      ∀ x ∈ sparseProbeCell B.side (sites h) (1 / 4), ∀ d : Bool,
        torusDistance B.side (s.sparseWholePeriodAnchor root (s.sparseRootExterior root p).1 d) x ≤ 4 * R) →
    let N := (Fintype.card I : ℝ) * R ^ 3
    ENNReal.ofReal (δ * N) ≤ (∑ h : I, ∫⁻ p, ((roots h p.1 p.2.1).card : ℝ≥0∞) ∂η) →
    (∑ h : I, ∫⁻ p, ((roots h p.1 p.2.1).card : ℝ≥0∞) ∂η) ≤ ENNReal.ofReal (U * N) →
    cβ ≤ T.val⁻¹ / 2 → (8 / Real.sqrt (2 * c₀)) * Real.sqrt (2 * t) ≤ t →
    β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ full.side.val ^ 2 → 0 < u → u ≤ 1 / 2 → u ^ 2 ≤ β₀ / 4 →
    8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H → 6 * H < full.side.val →
    a.range ≤ A * u → a.range ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + a.range ≤ 1 → 8 * H ≤ t →
    ∀ cutoff : Time, 0 < (cutoff : ℝ) →
    let start := (T.val⁻¹ / 2) * (cutoff : ℝ)
    start ≤ β₀ / 4 → buffer + u ^ 2 ≤ start →
    BoundedQuarterWideDensityCaps full a T S ε μ (6 * H)
      (fun i ↦ localTorusPositionProject B.side (origin i)) A →
    (∀ i q x, x ∈ torusTrimmedMeshCell B.side (sites (i, q)) (3 / 8) →
      ∀ l, dist (localTorusPositionProject B.side (origin i) l) (x l) ≤ 3 * H / 2) →
    let old (i : I) (p : CanonicalLoopSample B) := roots i p.1 p.2.1
    (∀ i p r, r ∈ old i p → ∀ (d : Fin 2) l,
      dist (localTorusPositionProject B.side (origin i) l)
        (p.2.1.1 (sparseProbeWarmAnchorLabel B k d p r) l) ≤ 3 * H / 2) →
    let near := {p : Torus B.side × Torus B.side | torusDistance B.side p.1 p.2 ≤ a.range + rStay + rClear}
    (∀ p i r, r ∈ old i p → ∀ c : SparseProbeAnchorOffset H, ∀ d : Fin 2,
      sparseProbeAnchorPass (fun i ↦ sparseProbeRelativeAnchorCell B.side H (origin i) c) near M p.2.1.1
        (sparseProbeWarmAnchorLabel B k d p r)) →
    let E := ENNReal.ofReal ((5 * H) ^ 3) * (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) *
      (2 * (ENNReal.ofReal (Cbath * (Real.sqrt (2 * start) / rStay) ^ 3) +
        (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
          (ENNReal.ofReal (Real.sqrt start / (rClear / 2)) * K₁)) +
        ENNReal.ofReal (4 * u * t) * (ENNReal.ofReal (1 + 2 * A) * K₂))
    E ≤ ENNReal.ofReal (δ / 8 * N) →
    let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
    let self := ENNReal.ofReal (Cself * u * t) + ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail full.side.val (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀))
    self ≤ ENNReal.ofReal (δ / (8 * (U + 1))) →
    ENNReal.ofReal (density * (S.card : ℝ) * (r / 4) ^ 3) ≤
      (∫⁻ p, ((canonicalTerminalLongLabels B (sparseProbeRegion full.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞) ∂η) := by
  obtain ⟨Cself, hCself, hDensityParams⟩ :=
    exists_warmBoundedQuarterGroupedLongMean_of_pinSpeed hC hν hcβ hδ hA hU
  obtain ⟨Cbath, hCbath, K₁, hK₁, hUniform⟩ :=
    exists_warmBoundedQuarterFixedOffsetCharge_uniformInitial_of_periodLowerBound hMμ hR₀ hβ₀ hβ₀₁
  refine ⟨Cself, Cbath, hCself, hCbath, K₁, hK₁, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₂, hK₂, hBath⟩ := hUniform hBuffer
  refine ⟨K₂, hK₂, ?_⟩
  intro c₀ c₁ hc₀ hc₁
  obtain ⟨density, ε₀, hD, hε₀, hDensity⟩ := hDensityParams hc₀ hc₁
  refine ⟨density, ε₀, hD, hε₀, ?_⟩
  intro I Q _ _ full a T k m j₀ hm hj₀ sites ε μ K R H u rStay rClear hε hε' hμ
    S r t w hrK hSide hT hR hLo hHi hRoom hGrowth j hj B η origin roots M hRoots hLong hGeo N hOcc hUpper
    hβ hPinSpeed hβ' hSide' hu hu' huβ hMesh hH hH' hRange hRadius hStay hClear hStay' hSpeed cutoff hCutoff start hStart hCutTime
    hWide hProbe old hGuard near hPass E hE count self hSelf
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / r ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)).trans_le (sparseProbeQuarterField_le full.side S hε x)
  have hq : staticFieldSectorWeight full (.bounded a) T w (-1) μ j = 1 :=
    staticFieldSectorWeight_eq_one_of_active full _ T hw hwAbs _ _ j (boundedPartitionFunction_pos full a T) hj
  have hOld (i : I) (l : Fin B.particles) : MeasurableSet {p | l ∈ old i p} := by
    let f (p : CanonicalLoopSample B) : ℝ≥0∞ := if l ∈ old i p then 1 else 0
    have hf : Measurable f := by
      apply measurable_from_prod_countable_right
      intro σ
      exact measurable_const.ite ((hRoots i σ l).preimage measurable_fst) measurable_const
    convert hf (measurableSet_singleton 1) using 1
    ext p
    by_cases hp : l ∈ old i p <;> simp [f, hp]
  have hMesh' : 4 * u ^ 2 ≤ T.val⁻¹ / 2 := by nlinarith only [hMesh, sq_nonneg u]
  have hBuffer' : buffer < T.val⁻¹ / 2 := by linarith only [hCutTime, hStart, sq_nonneg u, hβ', hβ₀]
  refine hDensity full a T k hm sites hε hε' hrK hSide hT hR hLo hHi hRoom hGrowth j hj roots hRoots hLong hGeo
    hOcc hUpper hβ hPinSpeed hu (hu'.trans (by norm_num)) hRange hMesh' cutoff hCutoff hBuffer' hCutTime E ?_ hE hSelf
  intro q z hz
  let x (i : I) := z + sparseProbeMeshCoreShift full.side (sites (i, q))
  have hx (i : I) (l : Fin 3) : dist (localTorusPositionProject B.side (origin i) l) (x i l) ≤ 3 * H / 2 := by
    refine hProbe i q (x i) ?_ l
    rw [torusTrimmedMeshCell_eq_sparseProbeShiftedCore full.side hm (sites (i, q)) (by norm_num)]
    simpa only [sparseProbeShiftedCore, Set.mem_preimage, x, add_sub_cancel_right] using hz
  have h := hBath full a T k hj₀ S hε hμ hA hβ' hSide' hu hu' huβ hMesh hH hH' a.range_pos.le hRadius hStay hClear
    hStay' hSpeed origin x old M cutoff hCutoff hStart hWide hx hOld (fun i p l hl ↦ hLong i p.1 p.2.1 l hl) hGuard hPass
  change (∑ i, ENNReal.ofReal (staticFieldSectorWeight full (.bounded a) T w (-1) μ j) * ∫⁻ p,
    ∑ l ∈ old i p, sparseProbeWarmCanonicalBathCharge B T k l u buffer cutoff a.range (p, x i) ∂η) ≤ E at h
  simpa only [hq, ENNReal.ofReal_one, one_mul, old, x] using h

end
end BoseEinstein


