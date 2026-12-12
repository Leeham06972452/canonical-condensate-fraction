import BoseEinstein.WarmTransportMarkedTwoCutIntegral
import BoseEinstein.WarmTransportClosedEnvironment

/-! # Retained and original eligible counts in the canonical closed law -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext MarkedSegment OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

open private measurable_canonicalTerminalEligibleCount from BoseEinstein.CanonicalTerminalLongMarkMass
open private warmTransportFreeRootTerminalMass from BoseEinstein.WarmTransportTerminalRawMass

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 170000

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P" => Equiv.Perm (Fin b.particles)
local notation "M" => Fin b.particles → Bool
local notation "X" => Torus b.side
local notation "twoCut" => fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2)
local notation "stitch" => wholePeriodCanonicalStitch b T k
local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "B" => WarmTransportClosedBranch b
local notation "env" => WarmTransportClosedEnvironment b T k
local notation "st[" a "]" => stitch (Prod.fst a) (Prod.fst (Prod.snd a)) (Prod.snd (Prod.snd a))

/-- The retained terminal count on the physical environment before any
root is distinguished. -/
def warmTransportEnvironmentObservedTerminalCount (home U : Set X) (z : env) : ℝ≥0∞ :=
  match z.2 with
  | .inl _ => 0
  | .inr p => (st[z.1]).warmTransportObservedTerminalCount p.1.1.val r p.1.2 home U p.2

theorem measurable_warmTransportEnvironmentObservedTerminalCount {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    Measurable (warmTransportEnvironmentObservedTerminalCount b T k r home U) :=
  measurable_deletionSigmaFamily fun a ↦ Measurable.sumElim measurable_const
    (measurable_deletionSigmaFamily fun i ↦
      (st[a]).measurable_warmTransportObservedTerminalCount i.1.val r i.2 hHome hU)

/-- Expectation of a score of the actual retained count. The original
Bernoulli probabilities remain in this law, including the zero-count branch. -/
def wholePeriodCanonicalObservedMoment (α q : ℝ) (home U : Set X) (Φ : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ :=
  norm * (∑ a : P, ∑ c : P, ∑ m : M, ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) m) *
    let s := stitch a c m
    if h : Nonempty s.Active then
      let fill := s.canonicalFreezeFill (Classical.choice h)
      ∑ F : (Finset.univ : Finset s.Active).powerset, ∑ sel : RemainingArm F.val → Bool,
        ∫⁻ z, Φ (s.warmTransportObservedTerminalCount F.val r sel home U z)
          ∂s.warmTransportPhysicalClosedRecordLaw F.val v r reg clearance cap visitors fill q sel
    else Φ 0 * twoCut a c univ)

set_option maxHeartbeats 1700000 in
/-- The branch expansion is the integral under the normalized physical
closed environment, with the same observable on every branch. -/
theorem lintegral_warmTransportClosedEnvironment_observed_eq_moment
    (α q : ℝ) {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U)
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ z, Φ (warmTransportEnvironmentObservedTerminalCount b T k r home U z)
      ∂warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q) =
      wholePeriodCanonicalObservedMoment b T k v r reg clearance cap visitors α q home U Φ := by
  let g (a : B) (z : WarmTransportClosedBranchRecord b T k a) :=
    Φ (warmTransportEnvironmentObservedTerminalCount b T k r home U ⟨a, z⟩)
  have hG : Measurable (fun z : env ↦ Φ (warmTransportEnvironmentObservedTerminalCount b T k r home U z)) :=
    hΦ.comp (measurable_warmTransportEnvironmentObservedTerminalCount b T k r hHome hU)
  have hg (a : B) : Measurable (g a) :=
    hG.comp (measurableEmbedding_deletionSigmaMk a).measurable
  unfold wholePeriodCanonicalObservedMoment warmTransportClosedEnvironmentMeasure
  rw [lintegral_deletionSigmaEnvironment _ _ hG]
  simp_rw [mul_assoc, Fintype.sum_prod_type, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  change (∫⁻ z, g (a, c, m) z ∂warmTransportClosedBranchMeasure b T k v r reg clearance cap visitors
    q (a, c, m)) = _
  unfold warmTransportClosedBranchMeasure
  by_cases h : Nonempty (stitch a c m).Active
  · simp only [h, dite_true]
    have hGin : Measurable (fun z : WarmTransportClosedSelectionRecord b T k (a, c, m) ↦
        g (a, c, m) (.inr z)) := (hg (a, c, m)).comp measurable_inr
    rw [lintegral_map (hg (a, c, m)) measurable_inr, lintegral_deletionSigmaEnvironment _ _ hGin,
      Fintype.sum_sigma]
    simp only [one_mul, g, warmTransportEnvironmentObservedTerminalCount]
  · simp only [h, dite_false]
    rw [lintegral_map (hg (a, c, m)) measurable_inl]
    change (∫⁻ _, Φ 0 ∂(stitch a c m).fullyLiftedFreezeMeasure v) = _
    rw [lintegral_const, (stitch a c m).fullyLiftedFreezeMeasure_univ_eq_fixedTwoCut v]
    rfl

set_option maxHeartbeats 1800000 in
/-- Every increasing score of the retained count is controlled by the
same test of the original eligible count in the canonical marked law. -/
theorem wholePeriodCanonicalObservedMoment_le_eligible
    (hZ : 0 < interactionPartitionFunction b v T) (α : Icc (0 : ℝ) 1)
    {home U : Set X} (hU : MeasurableSet U) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors ε x x)
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ)
    (hMono : ∀ ⦃x y : ℝ≥0∞⦄, x ≤ y → y ≠ ∞ → Φ x ≤ Φ y) :
    wholePeriodCanonicalObservedMoment b T k v r reg clearance cap visitors α q home U Φ ≤
      ∫⁻ p, Φ (ENNReal.ofReal (canonicalTerminalEligibleCount b U (halfPieces k) (halfPieces k) p))
        ∂canonicalMarkedLoopMeasure b v T α := by
  have hScore : Measurable (fun p ↦ Φ (ENNReal.ofReal (canonicalTerminalEligibleCount b U
      (halfPieces k) (halfPieces k) p))) :=
    hΦ.comp (measurable_canonicalTerminalEligibleCount b hU _ _).ennreal_ofReal
  rw [lintegral_canonicalMarkedLoopMeasure_eq_stitchLabels b v T α hZ hScore]
  unfold wholePeriodCanonicalObservedMoment
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
    Finset.sum_le_sum fun m _ ↦ mul_le_mul' le_rfl ?_)
  let s := stitch a c m
  rw [← lintegral_fullyLiftedFreezeMeasure_eligibleCount_eq_twoCut b T k v a c m U hU hΦ]
  by_cases h : Nonempty s.Active
  · rw [dite_eq_left h]
    let fill := s.canonicalFreezeFill (Classical.choice h)
    have hE : Measurable (fun z ↦ Φ (s.warmTransportEligibleTerminalCount U z)) :=
      hΦ.comp (s.measurable_warmTransportEligibleTerminalCount hU)
    rw [← s.sum_lintegral_warmTransportPhysicalClosedRecordLaw_exterior v r reg clearance cap visitors fill
      hRange hr hε hq hq₁ hScale hSmall
        (fun F ↦ wholePeriodCanonicalClosedSupportedMean_ae_of_diagonal b T k v r reg clearance cap visitors
          hMean a c m F.val fill) hE]
    refine Finset.sum_le_sum fun F _ ↦ Finset.sum_le_sum fun sel _ ↦ lintegral_mono fun z ↦
      hMono (s.warmTransportObservedTerminalCount_le_eligible F.val r sel home U z) ?_
    apply ENNReal.sum_ne_top.mpr
    intro i _
    by_cases hi : s.physicalFreezeEnds z.1 i 0 ∈ U
    · simpa only [indicator_of_mem hi, Pi.one_apply] using ENNReal.one_ne_top
    · simpa only [indicator_of_notMem hi] using ENNReal.zero_ne_top
  · rw [dite_eq_right h]
    let : IsEmpty s.Active := ⟨fun i ↦ h ⟨i⟩⟩
    simp only [OpenArmWholePeriodStitch.warmTransportEligibleTerminalCount, Finset.sum_of_isEmpty, lintegral_const]
    exact mul_le_mul' le_rfl (s.fullyLiftedFreezeMeasure_univ_eq_fixedTwoCut v).symm.le

set_option maxHeartbeats 1600000 in
/-- The count moment is the exact native retained deletion mass with
the original Bernoulli factor restored. -/
theorem wholePeriodCanonicalObservedMoment_id_eq_terminalDeletion
    {α : ℝ} (hα : 0 < α) (q : ℝ) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    wholePeriodCanonicalObservedMoment b T k v r reg clearance cap visitors α q home U id =
      ENNReal.ofReal α * wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors α q home U univ := by
  let raw (a c : P) (m : M) :=
    ∑ t : (stitch a c m).FreeRootTag,
      warmTransportFreeRootTerminalMass v r reg clearance cap visitors (stitch a c m) t
        ((stitch a c m).canonicalFreezeFill t.root) q home U
  have hRaw : wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors α q home U univ =
      norm * (∑ a : P, ∑ c : P, ∑ m : M, wholePeriodCanonicalMarkWeight b α m * raw a c m) := by
    rw [wholePeriodCanonicalTerminalDeletion_univ_eq_sum_rawTerminalMass]
    congr 1
    simp only [WholePeriodCanonicalRawBranch, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    rfl
  rw [wholePeriodCanonicalObservedMoment, hRaw, mul_left_comm]
  simp_rw [Finset.mul_sum (a := ENNReal.ofReal α), ← mul_assoc, ofReal_mul_wholePeriodCanonicalMarkWeight b hα]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  let s := stitch a c m
  change (if h : Nonempty s.Active then _ else _) = raw a c m
  by_cases h : Nonempty s.Active
  · rw [dite_eq_left h]
    let fill := s.canonicalFreezeFill (Classical.choice h)
    unfold raw
    rw [s.sum_warmTransportFreeRootTerminalMass_eq_retained v r reg clearance cap visitors fill q home U]
    exact Finset.sum_congr rfl fun F _ ↦ s.sum_lintegral_warmTransportObservedTerminalCount_eq_retained
      F.val r v reg clearance cap visitors fill q home U hHome hU
  · rw [dite_eq_right h]
    let : IsEmpty s.FreeRootTag := ⟨fun t ↦ h ⟨t.root⟩⟩
    change (0 : ℝ≥0∞) * twoCut a c univ = ∑ t : s.FreeRootTag, _
    simp only [zero_mul, Finset.sum_of_isEmpty]

end
end BoseEinstein
