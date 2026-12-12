import BoseEinstein.SparseProbeHardSphereColdQuarterContacts
import BoseEinstein.SparseProbeQuarterEnvelopeDoubling
import BoseEinstein.SparseProbeBoundedQuarterRepeatedSupply

/-! # Finite hard-sphere quarter-density gain from the physical contact budget -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 1650000 in
/-- In an active sector, the exact normalized retained-root gains
supply the quarter-cell density required by the growing-temperature readout. -/
theorem sparseProbeQuarterActiveDensity_of_retainedGains
    (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) (ε μ density : ℝ)
    (j : Fin (b.particles + 1)) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (hActive : let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      staticFieldMaxSectorRatio b v T f (-(ε / radius ^ 2)) μ =
        staticFieldSectorRatio b v T f (-(ε / radius ^ 2)) μ j)
    (old : let B := b.withParticles j
      (τ σ : Equiv.Perm (Fin B.particles)) → (root : Fin B.particles) →
        Child m → SubperiodFrozenMarkSample B (Frozen root) → ℝ≥0∞)
    (gain : let B := b.withParticles j
      (τ σ : Equiv.Perm (Fin B.particles)) → (root : Fin B.particles) →
        Child m → SubperiodFrozenMarkExterior B (Frozen root) → ℝ≥0∞)
    (hOld : ∀ τ σ root i, i ∈ S → Measurable (old τ σ root i))
    (hGain : ∀ τ σ root i, i ∈ S → Measurable (gain τ σ root i))
    (hGainTop : ∀ τ σ root i, i ∈ S → ∀ e, gain τ σ root i e ≠ ∞)
    (hCompare : let B := b.withParticles j
      let radius := torusMeshWidth B.side m
      let inner := coldProbeHalfRegion B.side S (torusMeshCenter B.side) (radius / 4)
      let w := fun x ↦ (ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x
      ∀ τ σ root i, i ∈ S → ∀ e,
        gain τ σ root i e * staticProbeRootLocalMass B v l hr τ σ root w (old τ σ root i) e ≤
          staticProbeRootLocalMass B v l hr τ σ root w
            (staticProbeRootProbeIndicator B root (sparseProbeCell B.side i (1 / 4))) e)
    (hSupply : let B := b.withParticles j
      let radius := torusMeshWidth B.side m
      let inner := coldProbeHalfRegion B.side S (torusMeshCenter B.side) (radius / 4)
      let w := fun x ↦ (ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x
      let Z := canonicalStaticFieldLoopMeasure B v T w (-1) univ
      let c := ENNReal.ofReal ((B.particles.factorial : ℝ)⁻¹)
      ENNReal.ofReal (density * (volume : Measure (Torus B.side)).real inner) ≤
        (Z⁻¹ * c ^ 2) * (∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, ∫⁻ p,
          let E := splitTiltedSubperiodArms B (Frozen root) p
          gain τ σ root i E.1.1 * old τ σ root i E
          ∂staticProbeSubperiodLiftedBranch B v l hr τ σ w)) :
    sparseProbeQuarterActiveDensity b v T S ε μ density := by
  let B := b.withParticles j
  let radius := torusMeshWidth B.side m
  let inner := coldProbeHalfRegion B.side S (torusMeshCenter B.side) (radius / 4)
  let f := inner.indicator (fun _ ↦ (1 : ℝ))
  let s := ε / radius ^ 2
  let w := fun x ↦ s * f x
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hf₁ (x) : |f x| ≤ 1 := by by_cases h : x ∈ inner <;> simp [f, h]
  have hw : Measurable w := measurable_const.mul hf
  have hZj : 0 < interactionPartitionFunction B v T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := f)
      (-s) μ j (hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hf₁ (-s) μ hZ)
  let G (τ σ : Equiv.Perm (Fin B.particles)) := ∑ root, ∑ i ∈ S, ∫⁻ p,
    let E := splitTiltedSubperiodArms B (Frozen root) p
    gain τ σ root i E.1.1 * old τ σ root i E
    ∂staticProbeSubperiodLiftedBranch B v l hr τ σ w
  have hBranch (τ σ : Equiv.Perm (Fin B.particles)) : G τ σ ≤ ∫⁻ p,
      ENNReal.ofReal (cutProbeCount B (sparseProbeRegion B.side S (1 / 4)) p.1.1.2)
      ∂staticProbeSubperiodLiftedBranch B v l hr τ σ w :=
    lintegral_staticProbeSubperiodLiftedBranch_sparseGains_le_cutCount B v hl hr τ σ hw
      hm S (by norm_num : (1 / 4 : ℝ) ≤ 1) (old τ σ) (gain τ σ) (hOld τ σ) (hGain τ σ)
      (hGainTop τ σ) (hCompare τ σ)
  exact ⟨j, hActive, quarterRetained_density_le_of_branchGains B v T hZj hm S ε density
    hl hr ht G hBranch hSupply⟩

set_option maxHeartbeats 1300000 in
/-- The quarter-cell centered gain has a uniform Gaussian coefficient at
the coarse scale, for an exterior whose anchors are near the target. -/
private theorem exists_staticProbeRootLocalMass_hardSphereQuarterCenteredGain {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (b : Box) (v : SideLength) {l t R : ℝ} (_hl : 0 ≤ l) (ht : 0 < t),
        0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      ∀ (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
        (w : Torus b.side → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
      ∀ (M : ℝ), (∀ x, |w x| ≤ M) →
      ∀ (e : SubperiodFrozenMarkExterior b (Frozen root)) {m : ℕ} (i : Child m),
        (∀ x ∈ sparseProbeCell b.side i (1 / 4), ∀ d : Fin 2,
          torusDistance b.side (staticProbeRootAnchor b τ σ root e.1.1 d) x ≤ 4 * R) →
      ∀ (old : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞),
        (∀ x s, old ((e, fun _ ↦ x), s) ≤ 1) →
      ∀ (p : ℝ≥0∞), p ≤ staticProbeRootDirectSurvivingMass b (.hardSphere v) t τ σ root w e
        (sparseProbeCell b.side i (1 / 4)) (staticProbeRootCenteredEnd b τ σ root e 0)
        (staticProbeRootCenteredEnd b τ σ root e 1) (fun _ ↦ 1) →
      (ENNReal.ofReal (c / R ^ 3) * p) * staticProbeRootLocalMass b (.hardSphere v) l ht τ σ root w old e ≤
        staticProbeRootLocalMass b (.hardSphere v) l ht τ σ root w
          (staticProbeRootProbeIndicator b root (sparseProbeCell b.side i (1 / 4))) e := by
  obtain ⟨c, hc, h⟩ := exists_staticProbeRootLocalMass_replant_coarseWidth ha hA
  refine ⟨c, hc, ?_⟩
  intro b v l t R hl ht hR hLo hHi hSide τ σ root w hw hw₀ M hwM e m i hNear old hOld p hp
  let D := sparseProbeCell b.side i (1 / 4)
  have hD : MeasurableSet D := measurableSet_sparseProbeCell b.side i (1 / 4)
  let new := staticProbeRootProbeIndicator b root D
  have hNew : Measurable new := measurable_staticProbeRootProbeIndicator b root hD
  apply h b (.hardSphere v) hl ht hR hLo hHi hSide τ σ root w hw hw₀ M hwM e D hD hNear old new hOld hNew p
  refine hp.trans_eq ?_
  unfold staticProbeRootDirectSurvivingMass
  apply setLIntegral_congr_fun hD
  intro x hx
  apply lintegral_congr
  intro β
  have hOn : ∀ a, new ((e, fun _ ↦ x), a) = 1 := fun _ ↦ indicator_of_mem hx _
  simp only [hOn]

set_option maxHeartbeats 1900000 in
/-- At a one-period active sector the exact mean number of retained roots,
after the centered bath-contact budget, gives the pressure-test density. -/
theorem exists_sparseProbeQuarterActiveDensity_hardSphere_of_meshBudget
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν a A : ℝ} (hν : ν < 1) (ha : 0 < a) (hA : 0 < A) :
    ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧
      ∀ (b : Box) (v : SideLength) (T : Temperature), 0 < interactionPartitionFunction b (.hardSphere v) T →
      ∀ {m : ℕ} (_hm : 0 < m) (S : Finset (Child m)) {ε μ density l t R K : ℝ}
        (_hε : 0 ≤ ε) (_hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      let w := fun x ↦ (ε / radius ^ 2) * f x
      radius ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 →
      0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      SparseTorusGrowth b.side (fun i : S ↦ torusMeshCenter b.side i.val) radius K C ν →
      ∀ (j : Fin (b.particles + 1)),
        staticFieldMaxSectorRatio b (.hardSphere v) T f (-(ε / radius ^ 2)) μ =
          staticFieldSectorRatio b (.hardSphere v) T f (-(ε / radius ^ 2)) μ j →
      let B := b.withParticles j
      ∀ (old : QuarterRetainedOldTest B (m := m)),
        (∀ τ σ root i, i ∈ S → Measurable (old τ σ root i)) →
        (∀ τ σ root i, i ∈ S → ∀ p, old τ σ root i p ≤ 1) →
        (∀ τ σ root i, i ∈ S → ∀ p, old τ σ root i p ≠ 0 →
          ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
            torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R) →
      let W := quarterRetainedRootMean B (.hardSphere v) T l ht S w old
      let vol := (radius / 4) ^ 3
      let g := ENNReal.ofReal (c / R ^ 3)
      (ENNReal.ofReal (density * (volume : Measure (Torus b.side)).real inner) ≤
        g * ENNReal.ofReal ((1 - F * ε) * vol) * W (fun _ _ _ _ _ ↦ 1) -
          g * W (fun τ σ root i e ↦ ENNReal.ofReal (hardSphereQuarterCenteredBathLoss B v t τ σ root i e))) →
      sparseProbeQuarterActiveDensity b (.hardSphere v) T S ε μ density := by
  obtain ⟨c, hc, hLocal⟩ := exists_staticProbeRootLocalMass_hardSphereQuarterCenteredGain ha hA
  obtain ⟨F, hF, hSurvive⟩ := exists_staticProbeRootDirectSurvivingMass_sparse_lower
    (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hC) hν
  refine ⟨c, F, hc, hF, ?_⟩
  intro b v T hZ m hm S ε μ density l t R K hε hl ht hClock radius inner f w hRK hSide hT hR hLo hHi hRoom
    hGrowth j hj B old hOld hOld₁ hNear W vol g hBudget
  have hradius : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hw : Measurable w := measurable_const.mul hf
  have hw₀ (x) : 0 ≤ w x := mul_nonneg (div_nonneg hε (sq_nonneg _))
    (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hw₁ (x) : |w x| ≤ ε / radius ^ 2 := by
    by_cases hx : x ∈ inner
    · simp [w, f, hx, abs_of_nonneg (div_nonneg hε (sq_nonneg radius))]
    · simpa [w, f, hx] using div_nonneg hε (sq_nonneg radius)
  obtain ⟨hDup, hEnv⟩ := sparseProbeQuarter_sameCouplingEnvelope b.side hm S hε hGrowth
  let z (i : Fin 2 × S) := torusMeshCenter b.side i.2.val
  let loss := hardSphereQuarterCenteredBathLoss B v t (m := m)
  have hLoss (τ σ root i) (_ : i ∈ S) : Measurable (loss τ σ root i) :=
    measurable_staticProbeRootDirectBathContactMass_centered B v t τ σ root
      (sparseProbeCell B.side i (1 / 4))
  let gain : QuarterRetainedExteriorWeight B (m := m) :=
    fun τ σ root i e ↦ g * ENNReal.ofReal (max 0 ((1 - F * ε) * vol - loss τ σ root i e))
  have hGain (τ σ root i) (hi : i ∈ S) : Measurable (gain τ σ root i) :=
    (measurable_const.max (measurable_const.sub (hLoss τ σ root i hi))).ennreal_ofReal.const_mul g
  have hTop (τ σ root i) (_ : i ∈ S) (e) : gain τ σ root i e ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hCompare (τ σ root i) (hi : i ∈ S) (e) :
      gain τ σ root i e * staticProbeRootLocalMass B (.hardSphere v) l ht τ σ root w (old τ σ root i) e ≤
        staticProbeRootLocalMass B (.hardSphere v) l ht τ σ root w
          (staticProbeRootProbeIndicator B root (sparseProbeCell B.side i (1 / 4))) e := by
    by_cases hAny : ∃ x : Torus B.side, ∃ f : RemainingArm (Frozen root) → CanonicalSubperiodLift B,
        old τ σ root i ((e, fun _ ↦ x), f) ≠ 0
    · obtain ⟨x, f, hOldPos⟩ := hAny
      let D := sparseProbeCell B.side i (1 / 4)
      have hD : (volume : Measure (Torus B.side)).real D = vol := by
        rw [Measure.real, volume_sparseProbeCell B.side hm i (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1),
          ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hradius.le) 3)]
        change ((1 / 4 : ℝ) * radius) ^ 3 = (radius / 4) ^ 3
        ring
      have hProb := hSurvive B z hradius hRK hSide ht hT hDup v τ σ root hε hw hw₀ hEnv e D
        (measurable_staticProbeRootCenteredEnd B τ σ root e 0)
        (measurable_staticProbeRootCenteredEnd B τ σ root e 1)
      rw [hD] at hProb
      exact hLocal B v hl.le ht hR hLo hHi hRoom τ σ root w hw hw₀ _ hw₁ e i
        (hNear τ σ root i hi ((e, fun _ ↦ x), f) hOldPos) (old τ σ root i)
        (fun y f ↦ hOld₁ τ σ root i hi ((e, fun _ ↦ y), f)) _ hProb
    · have hZero (x : Torus B.side) (f : RemainingArm (Frozen root) → CanonicalSubperiodLift B) :
          old τ σ root i ((e, fun _ ↦ x), f) = 0 := not_ne_iff.mp (fun h ↦ hAny ⟨x, f, h⟩)
      have hM : staticProbeRootLocalMass B (.hardSphere v) l ht τ σ root w (old τ σ root i) e = 0 := by
        simp only [staticProbeRootLocalMass, hZero, mul_zero, lintegral_zero]
      rw [hM, mul_zero]
      exact zero_le
  have hSupply : ENNReal.ofReal (density * (volume : Measure (Torus b.side)).real inner) ≤ W gain :=
    hBudget.trans (tsub_le_iff_right.mpr
      (quarterRetainedRootMean_gain_add_contact_ge (b := B) (.hardSphere v) T l ht S w old hOld loss hLoss
        (fun _ _ _ _ _ ↦ ENNReal.toReal_nonneg) (c / R ^ 3) ((1 - F * ε) * vol)))
  exact sparseProbeQuarterActiveDensity_of_retainedGains b (.hardSphere v) T hZ hm S ε μ density j
    hl ht hClock hj old gain hOld hGain hTop hCompare hSupply

set_option maxHeartbeats 1600000 in
/-- In the subperiod regime, a balanced coarse occupation floor gives a
positive density in the active quarter cells when discards and bath loss
each use at most one quarter of the coarse supply floor. The tilt stays
fixed on the full balanced list throughout the replanting comparisons. -/
theorem exists_sparseProbeQuarterActiveDensity_hardSphere_of_coarseLosses
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν a A δ : ℝ}
    (hν : ν < 1) (ha : 0 < a) (hA : 0 < A) (hδ : 0 < δ) :
    ∃ density ε₀ : ℝ, 0 < density ∧ 0 < ε₀ ∧
      ∀ (b : Box) (v : SideLength) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere v) T →
      ∀ {m : ℕ} (_hm : 0 < m) (S : Finset (Child m)) {ε μ l t R K : ℝ},
      0 ≤ ε → ε ≤ ε₀ → 0 < l → ∀ ht : 0 < t, l + t = T.val⁻¹ / 2 →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      let w := fun x ↦ (ε / radius ^ 2) * f x
      radius ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 →
      0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      SparseTorusGrowth b.side (fun i : S ↦ torusMeshCenter b.side i.val) radius K C ν →
      ∀ (j : Fin (b.particles + 1)),
        staticFieldMaxSectorRatio b (.hardSphere v) T f (-(ε / radius ^ 2)) μ =
          staticFieldSectorRatio b (.hardSphere v) T f (-(ε / radius ^ 2)) μ j →
      let B := b.withParticles j
      ∀ {I : Type*} [Fintype I] (home : Child m → I) (D : I → Set (Torus b.side)),
        (∀ k, MeasurableSet (D k)) → Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
      ∀ copies : ℕ, (∀ k, (S.filter (fun i ↦ home i = k)).card = copies) →
      ∀ (pass : (τ σ : Equiv.Perm (Fin B.particles)) → (root : Fin B.particles) →
          Child m → Set (SubperiodFrozenMarkSample B (Frozen root))),
        (∀ τ σ root i, i ∈ S → MeasurableSet (pass τ σ root i)) →
        (∀ τ σ root i, i ∈ S → ∀ p ∈ pass τ σ root i,
          p.1.2 ⟨root, by simp⟩ ∈ D (home i) →
          ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
            torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R) →
      let source : QuarterRetainedOldTest B (m := m) :=
        fun _ _ root i ↦ staticProbeRootProbeIndicator B root (D (home i))
      let kept : QuarterRetainedOldTest B (m := m) :=
        fun τ σ root i ↦ (pass τ σ root i).indicator (source τ σ root i)
      let rejected : QuarterRetainedOldTest B (m := m) :=
        fun τ σ root i ↦ (pass τ σ root i)ᶜ.indicator (source τ σ root i)
      let base := (S.card : ℝ) * R ^ 3
      let vol := (radius / 4) ^ 3
      ENNReal.ofReal (δ * (Fintype.card I : ℝ) * R ^ 3) ≤
        (∫⁻ x in ⋃ k, D k, canonicalStaticFieldCutOneBodyDensity B (.hardSphere v) T w (-1) x) →
      quarterRetainedRootMean B (.hardSphere v) T l ht S w rejected (fun _ _ _ _ _ ↦ 1) ≤
        ENNReal.ofReal (δ / 4 * base) →
      quarterRetainedRootMean B (.hardSphere v) T l ht S w kept
        (fun τ σ root i e ↦ ENNReal.ofReal (hardSphereQuarterCenteredBathLoss B v t τ σ root i e)) ≤
        ENNReal.ofReal (δ / 4 * base * vol) →
      sparseProbeQuarterActiveDensity b (.hardSphere v) T S ε μ density := by
  obtain ⟨c, F, hc, hF, hInsert⟩ := exists_sparseProbeQuarterActiveDensity_hardSphere_of_meshBudget hC hν ha hA
  let density := c * δ / 4
  let ε₀ := (4 * (F + 1))⁻¹
  refine ⟨density, ε₀, by positivity, by positivity, ?_⟩
  intro b v T hZ m hm S ε μ l t R K hε hε₀ hl ht hClock radius inner f w hRK hSide hTK hR haR hAR hRoom hGrowth
    j hj B I _ home D hD hDisj copies hCopies pass hPass hNear source kept rejected base vol hSource hReject hBath
  have hSourceMeas (τ σ root i) (_ : i ∈ S) : Measurable (source τ σ root i) :=
    measurable_staticProbeRootProbeIndicator B root (hD (home i))
  have hKeptMeas (τ σ root i) (hi : i ∈ S) : Measurable (kept τ σ root i) :=
    (hSourceMeas τ σ root i hi).indicator (hPass τ σ root i hi)
  have hKept₁ (τ σ root i) (_ : i ∈ S) (p) : kept τ σ root i p ≤ 1 := by
    by_cases hp : p ∈ pass τ σ root i
    · change (pass τ σ root i).indicator (source τ σ root i) p ≤ 1
      rw [indicator_of_mem hp]
      exact indicator_le (fun _ _ ↦ le_rfl) _
    · exact (indicator_of_notMem hp _).le.trans zero_le_one
  have hKeptNear (τ σ root i) (hi : i ∈ S) (p) (hp : kept τ σ root i p ≠ 0) :
      ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
        torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R := by
    have hP : p ∈ pass τ σ root i := by
      by_contra h
      exact hp (indicator_of_notMem h _)
    have hIn : p.1.2 ⟨root, by simp⟩ ∈ D (home i) := by
      by_contra h
      apply hp
      exact (indicator_of_mem hP _).trans (indicator_of_notMem h _)
    exact hNear τ σ root i hi p hP hIn
  refine hInsert b v T hZ hm S hε hl ht hClock hRK hSide hTK hR haR hAR hRoom hGrowth
    j hj kept hKeptMeas hKept₁ hKeptNear ?_
  have hw : Measurable w := measurable_const.mul
    (measurable_const.indicator (measurableSet_coldProbeHalfRegion _ _ _ _))
  have hwM (x : Torus b.side) : |w x| ≤ ε / radius ^ 2 := by
    by_cases hx : x ∈ inner
    · simp [w, f, hx, abs_of_nonneg (div_nonneg hε (sq_nonneg radius))]
    · simpa [w, f, hx] using div_nonneg hε (sq_nonneg radius)
  have hCard : S.card = Fintype.card I * copies := by
    rw [Finset.card_eq_sum_card_fiberwise (f := home) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    simp [hCopies]
  let W := quarterRetainedRootMean B (.hardSphere v) T l ht S w kept
  let one : QuarterRetainedExteriorWeight B (m := m) := fun _ _ _ _ _ ↦ 1
  have hf : Measurable f := measurable_const.indicator (measurableSet_coldProbeHalfRegion _ _ _ _)
  have hf₁ (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ inner <;> simp [f, hx]
  have hZB : 0 < interactionPartitionFunction B (.hardSphere v) T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b (.hardSphere v) T (f := f)
      (-(ε / radius ^ 2)) μ j
      (hj ▸ staticFieldMaxSectorRatio_pos b (.hardSphere v) T hf hf₁ (-(ε / radius ^ 2)) μ hZ)
  have hWhole : ENNReal.ofReal (δ * base) ≤
      quarterRetainedRootMean B (.hardSphere v) T l ht S w source one := by
    rw [quarterRetainedRootMean_balanced_eq_coarseCutMass B (.hardSphere v) T
      hZB hl ht hClock S home D hD hDisj copies hCopies hw hwM]
    refine ((mul_le_mul' (le_refl (a := (copies : ℝ≥0∞))) hSource)).trans_eq' ?_
    rw [← ENNReal.ofReal_natCast copies, ← ENNReal.ofReal_mul (Nat.cast_nonneg copies)]
    congr 1
    simp only [base, hCard, Nat.cast_mul]
    ring
  have hSplit := quarterRetainedRootMean_thin_add_compl B (.hardSphere v) T l ht S w source one pass
    hSourceMeas (fun _ _ _ _ _ ↦ measurable_const) hPass
  have hBase : 0 ≤ base := by dsimp only [base]; positivity
  have hKept : ENNReal.ofReal (3 * δ / 4 * base) ≤ W one := by
    have h := hWhole.trans (hSplit.symm.le.trans (add_le_add (le_refl (a := W one)) hReject))
    have h' := tsub_le_iff_right.mpr h
    rw [← ENNReal.ofReal_sub _ (by positivity : 0 ≤ δ / 4 * base)] at h'
    convert h' using 2
    ring
  have hVol : 0 ≤ vol := by
    have hRadius : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
    dsimp only [vol]
    positivity
  have hE : F * ε ≤ 1 / 4 := by
    have hDen : 0 < 4 * (F + 1) := by positivity
    have h₁ : ε * (4 * (F + 1)) ≤ 1 := (le_div_iff₀ hDen).mp (by simpa only [one_div] using hε₀)
    nlinarith only [h₁, hε]
  let g := ENNReal.ofReal (c / R ^ 3)
  have hGain : ENNReal.ofReal ((c / R ^ 3) * ((3 / 4) * vol) * (3 * δ / 4 * base)) ≤
      g * ENNReal.ofReal ((1 - F * ε) * vol) * W one := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith only [hE]) hVol))) hKept
  have hLoss : g * W (fun τ σ root i e ↦ ENNReal.ofReal (hardSphereQuarterCenteredBathLoss B v t τ σ root i e)) ≤
      ENNReal.ofReal ((c / R ^ 3) * (δ / 4 * base * vol)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hBath
  refine le_trans ?_ (tsub_le_tsub hGain hLoss)
  rw [← ENNReal.ofReal_sub _ (by positivity), volume_real_coldProbeQuarterCells b.side hm S]
  apply ENNReal.ofReal_le_ofReal
  have hCancel : c / R ^ 3 * base = c * S.card := by
    dsimp only [base]
    field_simp [hR.ne']
  change density * ((S.card : ℝ) * vol) ≤
    (c / R ^ 3) * (3 / 4 * vol) * (3 * δ / 4 * base) - (c / R ^ 3) * (δ / 4 * base * vol)
  rw [show (c / R ^ 3) * (3 / 4 * vol) * (3 * δ / 4 * base) - (c / R ^ 3) * (δ / 4 * base * vol) =
    (5 / 16 * δ) * (c / R ^ 3 * base) * vol by ring, hCancel]
  dsimp only [density]
  nlinarith only [show 0 ≤ c * δ * (S.card : ℝ) * vol by positivity]

end
end BoseEinstein
