import BoseEinstein.SparseProbeWarmBoundedQuarterGroupedMean
import BoseEinstein.SparseProbeWarmBoundedQuarterDensity

/-! Use the same many-period coarse root selection for supply and centered contact loss. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

private theorem sparseProbeWarmQuarter_anchorScale {c₀ t R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R)
    (ht : c₀ * R ^ 2 ≤ t) : 4 * R ≤ (8 / Real.sqrt (2 * c₀) / 2) * Real.sqrt (2 * t) := by
  have hS : Real.sqrt (2 * c₀) * R ≤ Real.sqrt (2 * t) := by
    rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * c₀)]
    apply Real.sqrt_le_sqrt
    linarith only [ht, show 2 * c₀ * R ^ 2 = 2 * (c₀ * R ^ 2) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by positivity))
  have hS₀ : Real.sqrt (2 * c₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show 8 / Real.sqrt (2 * c₀) / 2 * (Real.sqrt (2 * c₀) * R) = 4 * R by field_simp; ring]

set_option maxHeartbeats 2500000 in
/-- This is the finite many-period bounded quarter-density estimate with the
actual coarse assignment. It takes the numerical self bound and the physical
common-offset bath charge, then proves the requisite integrated contact bound. -/
theorem exists_sparseProbeQuarterActiveDensity_bounded_of_groupedCharges
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν c₀ c₁ δ A U : ℝ} (hν : ν < 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hδ : 0 < δ) (hA : 0 ≤ A) (hU : 0 ≤ U) :
    ∃ density ε₀ Cself : ℝ, 0 < density ∧ 0 < ε₀ ∧ 0 ≤ Cself ∧
    ∀ {I Q : Type*} [Fintype I] [Fintype Q] (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
      {m : ℕ} (hm : 0 < m) (sites : I × Q ↪ Child m) {ε μ K R : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
    let S := Finset.univ.map sites
    let r := torusMeshWidth b.side m
    let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let w := sparseProbeQuarterField b.side S ε
    r ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 → 0 < R → c₀ * R ^ 2 ≤ t →
    t ≤ c₁ * R ^ 2 → t + t ≤ b.side.val ^ 2 →
    SparseTorusGrowth b.side (fun q : S ↦ torusMeshCenter b.side q.val) r K C ν →
    ∀ (j : Fin (b.particles + 1)),
    staticFieldMaxSectorRatio b (.bounded a) T w (-1) μ = staticFieldSectorRatio b (.bounded a) T w (-1) μ j →
    let B := b.withParticles j
    let η := canonicalStaticFieldTiltedLaw B (.bounded a) T w (-1)
    ∀ (roots : I → Equiv.Perm (Fin B.particles) → LabelledEndpoints B → Finset (Fin B.particles)),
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
    c₀ ≤ T.val⁻¹ / 2 → ∀ {u buffer : ℝ}, 0 < u → a.range ≤ A * u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 →
    ∀ (cutoff : Time), 0 < (cutoff : ℝ) → buffer < T.val⁻¹ / 2 →
    buffer + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ) → ∀ E : ℝ≥0∞,
    let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
    let charge (i : Fin B.particles) := sparseProbeWarmCanonicalBathCharge B T k i u buffer cutoff a.range
    (∀ q : Q, ∀ z ∈ D₀, (∑ h, ∫⁻ old, ∑ i ∈ roots h old.1 old.2.1,
      charge i (old, z + sparseProbeMeshCoreShift b.side (sites (h, q))) ∂η) ≤ E) →
    E ≤ ENNReal.ofReal (δ / 8 * N) →
    let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
    let self := ENNReal.ofReal (Cself * u * t) + ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀))
    self ≤ ENNReal.ofReal (δ / (8 * (U + 1))) →
    sparseProbeQuarterActiveDensity b (.bounded a) T S ε μ density := by
  let H := 8 / Real.sqrt (2 * c₀)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  obtain ⟨D, ε₀, hD, hε₀, hDensity⟩ :=
    exists_sparseProbeQuarterActiveDensity_bounded_of_manyPeriodContactBudget hC hν hc₀ hc₁ hδ
  obtain ⟨Cself, hCself, hContact⟩ := exists_warmBoundedQuarterBalancedContactMean_le hc₀ hA hH
  refine ⟨D, ε₀, Cself, hD, hε₀, hCself, ?_⟩
  intro I Q _ _ b a T k m hm sites ε μ K R hε hε' S r t w hrK hSide hT hR hLo hHi hRoom hGrowth j hj
    B η roots hRoots hLong hGeo N hOcc hUpper hβ u buffer hu hRange hMesh cutoff hCut hBuffer hCutTime E
    D₀ charge hOffset hE count self hSelf
  have : IsProbabilityMeasure (canonicalLoopMeasure B (.bounded a) T) :=
    isProbabilityMeasure_canonicalLoopMeasure B (.bounded a) T (boundedPartitionFunction_pos B a T)
  have : SFinite η := Measure.withDensity.instSFinite
  have hNear := sparseProbeWarmQuarter_anchorScale hc₀ hR hLo
  let old := warmBalancedQuarterRootTest B sites roots
  let W := warmQuarterRootMean B (.bounded a) T k S w
  let base := (S.card : ℝ) * R ^ 3
  let vol := (r / 4) ^ 3
  have hMass := warmQuarterRootMean_balanced_supply_eq B (.bounded a) T k w sites roots hRoots
  change W old = (Fintype.card Q : ℝ≥0∞) * ∑ h : I, ∫⁻ p, ((roots h p.1 p.2.1).card : ℝ≥0∞) ∂η at hMass
  have hCard : S.card = Fintype.card I * Fintype.card Q := by simp [S]
  have hScale (x : ℝ) : (Fintype.card Q : ℝ≥0∞) * ENNReal.ofReal (x * N) = ENNReal.ofReal (x * base) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [N, base, hCard, Nat.cast_mul]
    ring
  have hSource : ENNReal.ofReal (δ * base) ≤ W old := by
    rw [hMass, ← hScale]
    exact mul_le_mul' le_rfl hOcc
  have hOldUpper : W old ≤ ENNReal.ofReal (U * base) := by
    rw [hMass, ← hScale]
    exact mul_le_mul' le_rfl hUpper
  refine hDensity b a T k hm S hε hε' hrK hSide hT hR hLo hHi hRoom hGrowth j hj old
    (fun q _ i σ ↦ measurable_warmBalancedQuarterRootTest B sites roots hRoots q i σ) ?_ ?_ ?_ hSource ?_
  · intro q hq i σ p
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hq
    change warmBalancedQuarterRootTest B sites roots (sites h) i σ p ≤ 1
    rw [warmBalancedQuarterRootTest_at]
    split_ifs <;> simp
  · intro q hq i σ hi p
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hq
    change warmBalancedQuarterRootTest B sites roots (sites h) i σ p = 0
    rw [warmBalancedQuarterRootTest_at, ite_eq_right (fun hR ↦ (not_lt_of_ge hi) (hLong _ _ _ _ hR))]
  · intro q hq i σ hl s root e hAny x hx d
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨y, ω, hOld⟩ := hAny
    let p := s.reconstruct (s.sparseRootInsert root e.1 y, (e.2, ω))
    have hi : i ∈ roots h.1 σ p.1 := by
      by_contra hn
      exact hOld ((warmBalancedQuarterRootTest_at B sites roots h i σ p).trans (ite_eq_right hn))
    have h := hGeo h i σ p hi hl x hx d
    rw [s.sparseRootExterior_reconstruct root e.1 y e.2 ω] at h
    exact h
  · have hB := hContact B a T k w hm sites roots hRoots (fun h old i hi ↦ hLong h old.1 old.2.1 i hi)
      (fun h old i hi hl x hx d ↦ (hGeo h i old.1 _ hi hl x hx d).trans hNear) hβ hu hRange hMesh
      cutoff hCut hBuffer hCutTime E hOffset
    refine hB.trans ?_
    refine (add_le_add (mul_le_mul' (mul_le_mul' le_rfl hSelf) hOldUpper) (mul_le_mul' hE le_rfl)).trans ?_
    have hVol : 0 ≤ vol := by
      have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
      unfold vol
      positivity
    have hBase : 0 ≤ base := by unfold base; positivity
    have hN : 0 ≤ N := by unfold N; positivity
    change ENNReal.ofReal vol * ENNReal.ofReal (δ / (8 * (U + 1))) * ENNReal.ofReal (U * base) +
        ENNReal.ofReal (δ / 8 * N) * ((Fintype.card Q : ℝ≥0∞) * ENNReal.ofReal vol) ≤
      ENNReal.ofReal (δ / 4 * base * vol)
    rw [show ENNReal.ofReal (δ / 8 * N) * ((Fintype.card Q : ℝ≥0∞) * ENNReal.ofReal vol) =
        ENNReal.ofReal (δ / 8 * base * vol) by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (δ / 8 * N)), hScale, ← ENNReal.ofReal_mul (by positivity)]]
    rw [← ENNReal.ofReal_mul hVol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hU' : δ / (8 * (U + 1)) * U ≤ δ / 8 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hδ]
    have hSelfBudget := mul_le_mul_of_nonneg_right hU' (mul_nonneg hVol hBase)
    nlinarith only [hSelfBudget]

end
end BoseEinstein
