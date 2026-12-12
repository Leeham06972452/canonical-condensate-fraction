import BoseEinstein.SparseProbeWarmBoundedQuarterGroupedDensity
import BoseEinstein.SparseProbeWarmSelfContactDrift

/-! Uniformize the centered contact coefficient over the coarse reach ratio. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion

open private sparseProbeWarmQuarter_anchorScale from BoseEinstein.SparseProbeWarmBoundedQuarterGroupedDensity

noncomputable section

set_option maxHeartbeats 2200000 in
/-- A bounded physical pin speed gives a self-contact coefficient that is
uniform in the full normalized anchor reach. Only the box-vanishing
winding term uses that reach. -/
theorem exists_warmQuarterRootCenteredContactLoss_le_canonicalCharge_of_pinSpeed {cβ A : ℝ}
    (hcβ : 0 < cβ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
      {m : ℕ} (q : Child m) (old : CanonicalLoopSample b) (i : Fin b.particles),
      ∀ (hLong : halfPieces k < rootedCycleLength old.1 i),
      let s := sparseWholePeriodStitch b T k old.1 i hLong
      let root := sparseWholePeriodActiveRoot b T k old.1 i hLong
      let p := fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) old.1 old.2
      let e := s.sparseRootExterior root p
      let D := sparseProbeCell b.side q (1 / 4)
      let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      cβ ≤ T.val⁻¹ / 2 → ∀ {H : ℝ}, 0 ≤ H → H * Real.sqrt (2 * t) ≤ t →
      (∀ x ∈ D, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 d) x ≤
        (H / 2) * Real.sqrt (2 * t)) →
      ∀ {u buffer : ℝ}, 0 < u → u ≤ 1 → a.range ≤ A * u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 →
      ∀ cutoff : Time, 0 < (cutoff : ℝ) → buffer < T.val⁻¹ / 2 →
        buffer + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ) →
      let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
      let self := ENNReal.ofReal (C * u * t) +
        ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
          sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * t)) H
      ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i old.1 p) ≤
        (volume : Measure (Torus b.side)) D * self +
          ∫⁻ x in D, sparseProbeWarmCanonicalBathCharge b T k i u buffer cutoff a.range (old, x) := by
  obtain ⟨C, hC, hSelf⟩ := exists_sparseWholePeriodDirectSelfBad_dilute_le_of_pinSpeed hcβ hA
  refine ⟨C, hC, ?_⟩
  intro b a T k m q old i hLong s root p e D t hβ H hH hSpeed hPins u buffer hu hu' hRange hMesh cutoff hCut
    hBuffer hCutTime count self
  have hT : s.armDuration.val = t := s.armDuration_val
  let proposal := staticProbeRootDirectProposal b D
  let P := s.sparseWholePeriodDirectSample root e.1 e.2 (s.sparseWholePeriodCenteredEnd root e.1 0)
    (s.sparseWholePeriodCenteredEnd root e.1 1)
  let clear := (fun p ↦ (s.reconstruct (P p)).2) ⁻¹' s.sparseWholePeriodLiveClear a.range
  let _ : IsFiniteMeasure proposal := by unfold proposal staticProbeRootDirectProposal; infer_instance
  have hLoss : ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i old.1 p) = proposal clearᶜ := by
    simp only [warmQuarterRootCenteredContactLoss, hLong, dite_true]
    change ENNReal.ofReal (proposal clearᶜ).toReal = _
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hD : MeasurableSet D := measurableSet_sparseProbeCell b.side q (1 / 4)
  have hCount : Fintype.card (SparseWarmPiece s) = 2 * halfPieces k := by
    simp only [SparseWarmPiece, Fintype.card_prod, Fintype.card_fin, s.pieceCount]
  have hBound (x : Torus b.side) (hx : x ∈ D) :=
    hSelf s root e.1 e.2 x hβ hH (by rwa [hT]) (fun d ↦ by rw [hT]; exact hPins x hx _) hu hu'
      a.range_pos.le hRange hMesh
  have hS (x : Torus b.side) (hx : x ∈ D) : (Bridge.law.prod Bridge.law)
      {β | s.sparseWholePeriodDirectSample root e.1 e.2 (fun _ ↦ s.sparseWholePeriodCenteredEnd root e.1 0 x)
        (fun _ ↦ s.sparseWholePeriodCenteredEnd root e.1 1 x) (x, β) ∈ s.sparseWholePeriodSelfBad a.range} ≤ self := by
    have h := hBound x hx
    dsimp only at h
    rwa [hCount, hT] at h
  have hReject := s.sparseWholePeriodDirect_rejected_le_volume_self_add_bath root a.range e.1 e.2 hD
    (fun d ↦ s.measurable_sparseWholePeriodCenteredEnd root e.1 d) hS
  have hBath : proposal (P ⁻¹' s.sparseWholePeriodBathBad a.range) =
      sparseProbeWarmCanonicalBathError b T k old i D a.range := by
    simp only [sparseProbeWarmCanonicalBathError, hLong, dite_true]
    rfl
  change proposal clearᶜ ≤ (volume : Measure (Torus b.side)) D * self +
    proposal (P ⁻¹' s.sparseWholePeriodBathBad a.range) at hReject
  rw [← hLoss, hBath] at hReject
  exact hReject.trans (add_le_add le_rfl
    (sparseProbeWarmCanonicalBathError_le_charge b T k old i D a.range hu cutoff hCut hMesh hBuffer hCutTime))

set_option maxHeartbeats 2400000 in
/-- The grouped centered loss has a self coefficient uniform in the normalized reach. -/
theorem exists_warmBoundedQuarterBalancedContactMean_le_of_pinSpeed {cβ A : ℝ}
    (hcβ : 0 < cβ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I Q : Type*} [Fintype I] [Fintype Q]
    (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ) (w : Torus b.side → ℝ)
    [SFinite (canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1))]
      {m : ℕ} (hm : 0 < m) (sites : I × Q ↪ Child m)
      (roots : I → Equiv.Perm (Fin b.particles) → LabelledEndpoints b → Finset (Fin b.particles)),
      (∀ h σ i, MeasurableSet {p | i ∈ roots h σ p}) →
      (∀ h (old : CanonicalLoopSample b) i, i ∈ roots h old.1 old.2.1 → halfPieces k < rootedCycleLength old.1 i) →
      let η := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
      let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let chrono (p : CanonicalLoopSample b) := fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2
      let D (h : I × Q) := sparseProbeCell b.side (sites h) (1 / 4)
      ∀ {H : ℝ}, 0 ≤ H → H * Real.sqrt (2 * t) ≤ t →
      (∀ h old i, i ∈ roots h.1 old.1 old.2.1 → ∀ hLong : halfPieces k < rootedCycleLength old.1 i,
        let s := sparseWholePeriodStitch b T k old.1 i hLong
        let root := sparseWholePeriodActiveRoot b T k old.1 i hLong
        let e := s.sparseRootExterior root (chrono old)
        ∀ x ∈ D h, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 d) x ≤
          (H / 2) * Real.sqrt (2 * t)) →
      cβ ≤ T.val⁻¹ / 2 → ∀ {u buffer : ℝ}, 0 < u → u ≤ 1 → a.range ≤ A * u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 →
      ∀ (cutoff : Time), 0 < (cutoff : ℝ) → buffer < T.val⁻¹ / 2 →
        buffer + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ) → ∀ E : ℝ≥0∞,
      let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
      let charge (i : Fin b.particles) := sparseProbeWarmCanonicalBathCharge b T k i u buffer cutoff a.range
      (∀ j : Q, ∀ z ∈ D₀, (∑ h, ∫⁻ old, ∑ i ∈ roots h old.1 old.2.1,
        charge i (old, z + sparseProbeMeshCoreShift b.side (sites (h, j))) ∂η) ≤ E) →
      let S := Finset.univ.map sites
      let old := warmBalancedQuarterRootTest b sites roots
      let W := warmQuarterRootMean b (.bounded a) T k S w
      let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
      let self := ENNReal.ofReal (C * u * t) + ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
        sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * t)) H
      let vol := ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3)
      W (fun q i σ p ↦ ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i σ p) * old q i σ p) ≤
        vol * self * W old + E * ((Fintype.card Q : ℝ≥0∞) * vol) := by
  obtain ⟨C, hC, hContact⟩ := exists_warmQuarterRootCenteredContactLoss_le_canonicalCharge_of_pinSpeed hcβ hA
  refine ⟨C, hC, ?_⟩
  intro I Q _ _ b a T k w _ m hm sites roots hRoots hLong η t chrono D H hH hSpeed hPins hβ u buffer hu hu₁ hRange hMesh cutoff
    hCut hBuffer hCutTime E D₀ charge hOffset S old W count self vol
  let retained (h : I) (p : CanonicalLoopSample b) := roots h p.1 p.2.1
  have hRoot (h : I) (i : Fin b.particles) : MeasurableSet {p | i ∈ retained h p} := by
    have hB : Measurable (fun p : CanonicalLoopSample b ↦ (if i ∈ retained h p then (1 : ℝ≥0∞) else 0)) := by
      apply measurable_from_prod_countable_right
      intro σ
      exact measurable_const.ite ((hRoots h σ i).preimage measurable_fst) measurable_const
    have hEq : (fun p : CanonicalLoopSample b ↦ (if i ∈ retained h p then (1 : ℝ≥0∞) else 0)) ⁻¹'
        ({1} : Set ℝ≥0∞) = {p | i ∈ retained h p} := by
      ext p
      by_cases hp : i ∈ retained h p <;> simp [hp]
    rw [← hEq]
    exact hB (measurableSet_singleton _)
  have hBath := warmQuarterBalancedChargeMean_le_of_fixedOffset b T k η hm sites retained hRoot u buffer cutoff a.range E hOffset
  have hV (h : I × Q) : (volume : Measure (Torus b.side)) (D h) = vol := by
    rw [volume_sparseProbeCell b.side hm _ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    congr 1
    ring
  let F (h : I × Q) (i : Fin b.particles) (p : CanonicalLoopSample b) := ∫⁻ x in D h, charge i (p, x)
  have hPoint (h : I × Q) (p : CanonicalLoopSample b) (i : Fin b.particles) (hi : i ∈ retained h.1 p) :
      ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k (sites h) i p.1 (chrono p)) ≤ vol * self + F h i p := by
    have hi' := hLong h.1 p i hi
    have hb := hContact b a T k (sites h) p i hi' hβ hH hSpeed (hPins h p i hi hi') hu hu₁ hRange hMesh cutoff hCut hBuffer hCutTime
    change _ ≤ (volume : Measure (Torus b.side)) (D h) * self + F h i p at hb
    rwa [hV h] at hb
  have hRead := warmQuarterRootMean_balanced_eq b (.bounded a) T k w sites roots hRoots
    (fun q i σ p ↦ ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i σ p))
    (fun q i σ ↦ (measurable_warmQuarterRootCenteredContactLoss b a T k q i σ).ennreal_ofReal)
  have hOld := warmQuarterRootMean_balanced_eq b (.bounded a) T k w sites roots hRoots (fun _ _ _ _ ↦ 1)
    (fun _ _ _ ↦ measurable_const)
  simp only [one_mul] at hOld
  change W old = _ at hOld
  refine hRead.trans_le ?_
  calc
    _ ≤ ∑ h : I × Q, ∫⁻ p, ∑ i ∈ retained h.1 p, (vol * self + F h i p) ∂η :=
      Finset.sum_le_sum fun h _ ↦ lintegral_mono fun p ↦ Finset.sum_le_sum fun i hi ↦ hPoint h p i hi
    _ = vol * self * W old + ∑ h : I × Q, ∫⁻ p, ∑ i ∈ retained h.1 p, F h i p ∂η := by
      have hMeas (h : I × Q) : Measurable (fun p ↦ ∑ i ∈ retained h.1 p, (1 : ℝ≥0∞)) :=
        measurable_sparseProbeFilteredRootSum (retained h.1) (hRoot h.1) _ (fun _ ↦ measurable_const)
      simp_rw [Finset.sum_add_distrib, show ∀ (h : I × Q) (p : CanonicalLoopSample b),
        (∑ _i ∈ retained h.1 p, vol * self) = (vol * self) * ∑ _i ∈ retained h.1 p, (1 : ℝ≥0∞) from
          fun h p ↦ by rw [Finset.mul_sum]; simp only [mul_one],
        lintegral_add_left ((hMeas _).const_mul _), lintegral_const_mul _ (hMeas _), Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [hOld]
    _ ≤ _ := add_le_add le_rfl hBath

set_option maxHeartbeats 2900000 in
/-- Positive bounded density with the self constant fixed before the coarse clock ratio. -/
theorem exists_sparseProbeQuarterActiveDensity_bounded_of_groupedCharges_of_pinSpeed
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν cβ δ A U : ℝ} (hν : ν < 1)
    (hcβ : 0 < cβ) (hδ : 0 < δ) (hA : 0 ≤ A) (hU : 0 ≤ U) :
    ∃ Cself : ℝ, 0 ≤ Cself ∧ ∀ {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ →
    ∃ density ε₀ : ℝ, 0 < density ∧ 0 < ε₀ ∧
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
    cβ ≤ T.val⁻¹ / 2 → (8 / Real.sqrt (2 * c₀)) * Real.sqrt (2 * t) ≤ t →
    ∀ {u buffer : ℝ}, 0 < u → u ≤ 1 → a.range ≤ A * u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 →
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
  obtain ⟨Cself, hCself, hContact⟩ := exists_warmBoundedQuarterBalancedContactMean_le_of_pinSpeed hcβ hA
  refine ⟨Cself, hCself, ?_⟩
  intro c₀ c₁ hc₀ hc₁
  let H := 8 / Real.sqrt (2 * c₀)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  obtain ⟨D, ε₀, hD, hε₀, hDensity⟩ :=
    exists_sparseProbeQuarterActiveDensity_bounded_of_manyPeriodContactBudget hC hν hc₀ hc₁ hδ
  refine ⟨D, ε₀, hD, hε₀, ?_⟩
  intro I Q _ _ b a T k m hm sites ε μ K R hε hε' S r t w hrK hSide hT hR hLo hHi hRoom hGrowth j hj
    B η roots hRoots hLong hGeo N hOcc hUpper hβ hSpeed u buffer hu hu₁ hRange hMesh cutoff hCut hBuffer hCutTime E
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
      hH hSpeed (fun h old i hi hl x hx d ↦ (hGeo h i old.1 _ hi hl x hx d).trans hNear) hβ hu hu₁ hRange hMesh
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
