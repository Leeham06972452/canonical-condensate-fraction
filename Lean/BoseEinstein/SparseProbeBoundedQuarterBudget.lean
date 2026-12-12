import BoseEinstein.SparseProbeQuarterGainBudget
import BoseEinstein.SparseProbeQuarterCenteredGain

/-! Exact finite bounded quarter-cell readout from retained roots and bath losses. -/

namespace BoseEinstein

open MeasureTheory Set
open GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The support-radius loss for the centered proposal into a quarter-cell. -/
def boundedQuarterCenteredBathLoss (b : Box) (v : BoundedRepulsion) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) {m : ℕ}
    (i : Child m) (e : SubperiodFrozenMarkExterior b (Frozen root)) : ℝ :=
  staticProbeRootDirectBathContactMass b ⟨v.range, v.range_pos⟩ t τ σ root e (sparseProbeCell b.side i (1 / 4))
    (staticProbeRootCenteredEnd b τ σ root e 0) (staticProbeRootCenteredEnd b τ σ root e 1)

set_option maxHeartbeats 1900000 in
/-- At a one-period active sector the exact mean number of retained roots,
after the centered bath-contact budget, gives the pressure-test density. -/
theorem exists_sparseProbeQuarterActiveDensity_bounded_of_centeredBudget
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν a A : ℝ} (hν : ν < 1) (ha : 0 < a) (hA : 0 < A) :
    ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧
      ∀ (b : Box) (v : BoundedRepulsion) (T : Temperature), 0 < interactionPartitionFunction b (.bounded v) T →
      ∀ {m : ℕ} (_hm : 0 < m) (S : Finset (Child m)) {ε μ density l t R K : ℝ}
        (_hε : 0 ≤ ε) (_hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      let w := fun x ↦ (ε / radius ^ 2) * f x
      radius ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 →
      0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      ∀ {ι : Type*} [Fintype ι] (z : ι → Torus b.side),
        SparseTorusGrowth b.side z radius K C ν →
        (∀ x, ENNReal.ofReal (w x) ≤
          ENNReal.ofReal (ε / radius ^ 2) * sparseTorusEnvelope b.side radius z x) →
      ∀ (j : Fin (b.particles + 1)),
        staticFieldMaxSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ =
          staticFieldSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ j →
      let B := b.withParticles j
      ∀ (old : QuarterRetainedOldTest B (m := m)),
        (∀ τ σ root i, i ∈ S → Measurable (old τ σ root i)) →
        (∀ τ σ root i, i ∈ S → ∀ p, old τ σ root i p ≤ 1) →
        (∀ τ σ root i, i ∈ S → ∀ p, old τ σ root i p ≠ 0 →
          ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
            torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R) →
      let W := quarterRetainedRootMean B (.bounded v) T l ht S w old
      let vol := (radius / 4) ^ 3
      let g := ENNReal.ofReal (c / R ^ 3)
      (ENNReal.ofReal (density * (volume : Measure (Torus b.side)).real inner) ≤
        g * ENNReal.ofReal ((1 - F * ε) * vol) * W (fun _ _ _ _ _ ↦ 1) -
          g * W (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss B v t τ σ root i e))) →
      sparseProbeQuarterActiveDensity b (.bounded v) T S ε μ density := by
  obtain ⟨c, hc, hLocal⟩ := exists_staticProbeRootLocalMass_quarterCenteredGain ha hA
  obtain ⟨F, hF, hSurvive⟩ := exists_staticProbeRootDirectSurvivingMass_bounded_contact_lower hC hν
  refine ⟨c, F, hc, hF, ?_⟩
  intro b v T hZ m hm S ε μ density l t R K hε hl ht hClock radius inner f w hRK hSide hT hR hLo hHi hRoom
    ι _ z hz hwSparse j hj B old hOld hOld₁ hNear W vol g hBudget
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
  let loss := boundedQuarterCenteredBathLoss B v t (m := m)
  have hLoss (τ σ root i) (_ : i ∈ S) : Measurable (loss τ σ root i) :=
    measurable_staticProbeRootDirectBathContactMass_centered B ⟨v.range, v.range_pos⟩ t τ σ root
      (sparseProbeCell B.side i (1 / 4))
  let gain : QuarterRetainedExteriorWeight B (m := m) :=
    fun τ σ root i e ↦ g * ENNReal.ofReal (max 0 ((1 - F * ε) * vol - loss τ σ root i e))
  have hGain (τ σ root i) (hi : i ∈ S) : Measurable (gain τ σ root i) :=
    (measurable_const.max (measurable_const.sub (hLoss τ σ root i hi))).ennreal_ofReal.const_mul g
  have hTop (τ σ root i) (_ : i ∈ S) (e) : gain τ σ root i e ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hCompare (τ σ root i) (hi : i ∈ S) (e) :
      gain τ σ root i e * staticProbeRootLocalMass B (.bounded v) l ht τ σ root w (old τ σ root i) e ≤
        staticProbeRootLocalMass B (.bounded v) l ht τ σ root w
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
      have hProb := hSurvive B z hradius hRK hSide ht hT hz v τ σ root hε hw hw₀ hwSparse e D
        (measurable_staticProbeRootCenteredEnd B τ σ root e 0)
        (measurable_staticProbeRootCenteredEnd B τ σ root e 1)
      rw [hD] at hProb
      exact hLocal B v hl.le ht hR hLo hHi hRoom τ σ root w hw hw₀ _ hw₁ e i
        (hNear τ σ root i hi ((e, fun _ ↦ x), f) hOldPos) (old τ σ root i)
        (fun y f ↦ hOld₁ τ σ root i hi ((e, fun _ ↦ y), f)) _ hProb
    · have hZero (x : Torus B.side) (f : RemainingArm (Frozen root) → CanonicalSubperiodLift B) :
          old τ σ root i ((e, fun _ ↦ x), f) = 0 := not_ne_iff.mp (fun h ↦ hAny ⟨x, f, h⟩)
      have hM : staticProbeRootLocalMass B (.bounded v) l ht τ σ root w (old τ σ root i) e = 0 := by
        simp only [staticProbeRootLocalMass, hZero, mul_zero, lintegral_zero]
      rw [hM, mul_zero]
      exact zero_le
  have hSupply : ENNReal.ofReal (density * (volume : Measure (Torus b.side)).real inner) ≤ W gain :=
    hBudget.trans (tsub_le_iff_right.mpr
      (quarterRetainedRootMean_gain_add_contact_ge (b := B) (.bounded v) T l ht S w old hOld loss hLoss
        (fun _ _ _ _ _ ↦ ENNReal.toReal_nonneg) (c / R ^ 3) ((1 - F * ε) * vol)))
  exact sparseProbeQuarterActiveDensity_bounded_of_retainedGains b v T hZ hm S ε μ density j
    hl ht hClock hj old gain hOld hGain hTop hCompare hSupply

end
end BoseEinstein
