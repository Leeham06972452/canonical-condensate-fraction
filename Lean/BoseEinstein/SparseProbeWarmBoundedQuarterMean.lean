import BoseEinstein.SparseProbeWholePeriodBoundedContactGain
import BoseEinstein.SparseProbeWholePeriodReadout
import BoseEinstein.SparseProbeQuarterEnvelopeDoubling
import BoseEinstein.SparseFieldHardSphereQuarterBathCap
import BoseEinstein.SparseProbeWarmAnchorBathIsolation

/-! Integrate the centered bounded replant contact budget in the exact many-period law. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private sparseWholePeriodRootMass_mul_exterior from BoseEinstein.SparseProbeWholePeriodGain

noncomputable section

/-- A physical warm quarter test for each target and original root name. -/
abbrev WarmQuarterRootTest (b : Box) (m : ℕ) :=
  Child m → Fin b.particles → Equiv.Perm (Fin b.particles) → LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞

/-- The sum of marked tests under the exact repulsively tilted loop law. -/
def warmQuarterRootMean (b : Box) (v : Interaction) (T : Temperature) (_k : ℕ)
    {m : ℕ} (S : Finset (Child m)) (w : Torus b.side → ℝ) (test : WarmQuarterRootTest b m) : ℝ≥0∞ :=
  ∑ q ∈ S, ∑ i : Fin b.particles, ∫⁻ p, test q i p.1
    (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2)
    ∂canonicalStaticFieldTiltedLaw b v T w (-1)

/-- The same centered geometric loss used in the bounded conditional replant
comparison, evaluated at the old sample's actual frozen exterior. -/
def warmQuarterRootCenteredContactLoss (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
    {m : ℕ} (q : Child m) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (p : LabelledEndpoints b × WholePeriodPathArray b) : ℝ :=
  if hσ : halfPieces k < rootedCycleLength σ i then
    let s := sparseWholePeriodStitch b T k σ i hσ
    let root := sparseWholePeriodActiveRoot b T k σ i hσ
    s.sparseWholePeriodCenteredContactLoss root a.range (sparseProbeCell b.side q (1 / 4))
      (s.sparseRootExterior root p)
  else 0

theorem measurable_warmQuarterRootCenteredContactLoss (b : Box) (a : BoundedRepulsion) (T : Temperature)
    (k : ℕ) {m : ℕ} (q : Child m) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (warmQuarterRootCenteredContactLoss b a T k q i σ) := by
  unfold warmQuarterRootCenteredContactLoss
  split
  · exact ((sparseWholePeriodStitch b T k σ i _).measurable_sparseWholePeriodCenteredContactLoss _ _ _).comp
      ((sparseWholePeriodStitch b T k σ i _).measurable_sparseRootExterior _)
  · exact measurable_const

private theorem warmQuarterRootCenteredContactLoss_nonneg (b : Box) (a : BoundedRepulsion) (T : Temperature)
    (k : ℕ) {m : ℕ} (q : Child m) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (p : LabelledEndpoints b × WholePeriodPathArray b) : 0 ≤ warmQuarterRootCenteredContactLoss b a T k q i σ p := by
  unfold warmQuarterRootCenteredContactLoss
  split
  · exact measureReal_nonneg
  · exact le_rfl

set_option maxHeartbeats 2500000 in
/-- The positive gain in the exact bounded old-root mean is carried by
the physical long labels in the quarter cells. The bath term uses the
actual centered support-range contact loss at each retained exterior. -/
theorem exists_warmBoundedQuarterLongMean_le_of_contactBudget {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν c₀ c₁ : ℝ} (hν : ν < 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
      {m : ℕ} (_hm : 0 < m) (S : Finset (Child m)) {ε K R : ℝ}, 0 ≤ ε →
      let r := torusMeshWidth b.side m
      let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let w := sparseProbeQuarterField b.side S ε
      let μ := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
      r ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 → 0 < R → c₀ * R ^ 2 ≤ t →
      t ≤ c₁ * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      SparseTorusGrowth b.side (fun q : S ↦ torusMeshCenter b.side q.val) r K C ν →
      ∀ (old : WarmQuarterRootTest b m), (∀ q ∈ S, ∀ i σ, Measurable (old q i σ)) →
      (∀ q ∈ S, ∀ i σ p, old q i σ p ≤ 1) →
      (∀ q ∈ S, ∀ i σ, rootedCycleLength σ i ≤ halfPieces k → ∀ p, old q i σ p = 0) →
      (∀ q ∈ S, ∀ i σ (hσ : halfPieces k < rootedCycleLength σ i),
        let s := sparseWholePeriodStitch b T k σ i hσ
        let root := sparseWholePeriodActiveRoot b T k σ i hσ
        ∀ e : s.SparseRootExterior root,
          (∃ x ω, old q i σ (s.reconstruct (s.sparseRootInsert root e.1 x, (e.2, ω))) ≠ 0) →
          ∀ x ∈ sparseProbeCell b.side q (1 / 4), ∀ d, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 d) x ≤ 4 * R) →
      let W := warmQuarterRootMean b (.bounded a) T k S w
      let vol := (r / 4) ^ 3
      let g := ENNReal.ofReal (c / R ^ 3)
      g * ENNReal.ofReal ((1 - F * ε) * vol) * W old -
          g * W (fun q i σ p ↦ ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i σ p) * old q i σ p) ≤
        ∫⁻ p, ((canonicalTerminalLongLabels b (sparseProbeRegion b.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞) ∂μ := by
  obtain ⟨c, F, hc, hF, hGain⟩ := exists_sparseWholePeriodBoundedRootMass_replant_contact
    (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hC) hν hc₀ hc₁
  refine ⟨c, F, hc, hF, ?_⟩
  intro b a T k m hm S ε K R hε r t w μ hrK hSide hT hR hLo hHi hRoom hGrowth old hOld hOld₁ hShort hNear W vol g
  let v := Interaction.bounded a
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hw₀ := sparseProbeQuarterField_nonneg b.side S hε
  have hwM (x : Torus b.side) : |w x| ≤ ε / r ^ 2 :=
    (abs_of_nonneg (hw₀ x)).le.trans (sparseProbeQuarterField_le b.side S hε x)
  let sites (i : Fin 2 × S) := torusMeshCenter b.side i.2.val
  obtain ⟨hDup, hSparse⟩ := sparseProbeQuarter_sameCouplingEnvelope b.side hm S hε hGrowth
  have hSparse' (x : Torus b.side) : ENNReal.ofReal (w x) ≤
      ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r sites x :=
    (congrArg ENNReal.ofReal (congrFun (sparseProbeQuarterField_eq_mul_indicator b.side S ε) x)).le.trans (hSparse x)
  let loss := warmQuarterRootCenteredContactLoss b a T k (m := m)
  let gain (q i σ p) := g * ENNReal.ofReal (max 0 ((1 - F * ε) * vol - loss q i σ p))
  let usable : WarmQuarterRootTest b m := fun q i σ p ↦ gain q i σ p * old q i σ p
  have hG (q i σ) : Measurable (gain q i σ) :=
    (measurable_const.max (measurable_const.sub (measurable_warmQuarterRootCenteredContactLoss b a T k q i σ))).ennreal_ofReal.const_mul g
  have hUsable : W usable ≤ ∫⁻ p, ((canonicalTerminalLongLabels b (sparseProbeRegion b.side S (1 / 4))
      (halfPieces k) p).card : ℝ≥0∞) ∂μ := by
    refine lintegral_sparseWholePeriodTiltedLaw_sparseGains_le b v T (boundedPartitionFunction_pos b a T)
      hw hwM k hm S (by norm_num) usable (fun q hq i σ ↦ (hG q i σ).mul (hOld q hq i σ))
      (fun q hq i σ hσ p ↦ by simp only [usable, hShort q hq i σ hσ p, mul_zero]) ?_
    intro q hq i σ hσ s root z ξ
    let _ : Fintype s.Exterior := Fintype.ofFinite s.Exterior
    let D := sparseProbeCell b.side q (1 / 4)
    let e : s.SparseRootExterior root := (z, ξ)
    let G (e : s.SparseRootExterior root) := g * ENNReal.ofReal (max 0 ((1 - F * ε) * vol -
      s.sparseWholePeriodCenteredContactLoss root a.range D e))
    have hTop : G e ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hEq : sparseWholePeriodTiltedTest b T w (usable q i σ) =
        fun p ↦ G (s.sparseRootExterior root p) * sparseWholePeriodTiltedTest b T w (old q i σ) p := by
      funext p
      simp only [sparseWholePeriodTiltedTest, usable, gain, loss, G, warmQuarterRootCenteredContactLoss, hσ, dite_true]
      ac_rfl
    rw [hEq, sparseWholePeriodRootMass_mul_exterior s root v _ G z ξ hTop]
    by_cases hAny : ∃ x ω, old q i σ (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))) ≠ 0
    · have hVol : (volume : Measure (Torus b.side)).real D = vol := by
        rw [Measure.real, volume_sparseProbeCell b.side hm q (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1), ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hr.le) 3)]
        change ((1 / 4 : ℝ) * r) ^ 3 = (r / 4) ^ 3
        ring
      have hArm : s.armDuration.val = t := s.armDuration_val
      have h := hGain s root a sites hr hrK hSide (hArm ▸ hT) hDup hR (hArm ▸ hLo) (hArm ▸ hHi) (hArm ▸ hRoom)
        hε hw hw₀ hwM hSparse' e (D := D) (measurableSet_sparseProbeCell b.side q (1 / 4))
        (hNear q hq i σ hσ e hAny) (old q i σ) (hOld₁ q hq i σ)
      dsimp only at h
      rw [hVol] at h
      exact h
    · have hZero (x : Torus b.side) (ω : s.ArmArray) : old q i σ
          (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))) = 0 := by
        by_contra h
        exact hAny ⟨x, ω, h⟩
      rw [show s.sparseWholePeriodRootMass root v (sparseWholePeriodTiltedTest b T w (old q i σ)) z ξ = _ from
        s.sparseWholePeriodRootMass_boundedTilted_eq_exterior_mul root a w (old q i σ) z ξ]
      simp only [sparseWholePeriodBoundedLiveRootMass, hZero,
        mul_zero, lintegral_zero, zero_le]
  let α := ENNReal.ofReal ((1 - F * ε) * vol)
  let lost : WarmQuarterRootTest b m := fun q i σ p ↦ ENNReal.ofReal (loss q i σ p) * old q i σ p
  have hPoint (q : Child m) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (p) :
      g * α * old q i σ p ≤ usable q i σ p + g * lost q i σ p := by
    have hL : 0 ≤ loss q i σ p := warmQuarterRootCenteredContactLoss_nonneg b a T k q i σ p
    have hα : α ≤ ENNReal.ofReal (max 0 ((1 - F * ε) * vol - loss q i σ p)) + ENNReal.ofReal (loss q i σ p) := by
      rw [← ENNReal.ofReal_add (le_max_left _ _) hL]
      exact ENNReal.ofReal_le_ofReal (by linarith only [le_max_right 0 ((1 - F * ε) * vol - loss q i σ p)])
    refine (mul_le_mul' (mul_le_mul' le_rfl hα) le_rfl).trans_eq ?_
    simp only [usable, gain, lost, mul_add, add_mul, mul_assoc]
  have hLocal (q : Child m) (hq : q ∈ S) (i : Fin b.particles) :
      g * α * (∫⁻ p, old q i p.1 (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2) ∂μ) ≤
      (∫⁻ p, usable q i p.1 (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2) ∂μ) +
      g * ∫⁻ p, lost q i p.1 (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2) ∂μ := by
    have hmG : Measurable (fun p : CanonicalLoopSample b ↦ usable q i p.1
        (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2)) := by
      apply measurable_from_prod_countable_right
      intro σ
      exact ((hG q i σ).mul (hOld q hq i σ)).comp (measurable_fixedTwoCutChronologicalPaths b _ _ σ)
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hmG]
    exact lintegral_mono fun p ↦ hPoint q i p.1 _
  have hAdd : g * α * W old ≤ W usable + g * W lost := by
    unfold W warmQuarterRootMean
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun i _ ↦ hLocal q hq i
  exact (tsub_le_iff_right.mpr hAdd).trans hUsable

end
end BoseEinstein
