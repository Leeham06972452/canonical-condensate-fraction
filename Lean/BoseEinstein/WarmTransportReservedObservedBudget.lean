import BoseEinstein.WarmTransportReservedNormalization
import BoseEinstein.WarmTransportRootDisintegration

/-! The selected-source error and mass bounds on the reserved physical branches. -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 170000

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "B" => WarmTransportClosedBranch b
local notation "X" => Torus b.side
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "Record[" a "]" => WarmTransportReservedSectionRecord b T k a
local notation "Reserved" => WarmTransportReservedEnvironment b T k
local notation "Closed" => WarmTransportClosedEnvironment b T k
local notation "physical" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors
local notation "sectionLaw" => warmTransportReservedSectionMeasure b T k v r reg clearance cap visitors
local notation "branchLaw" => warmTransportReservedBranchMeasure b T k v r reg clearance cap visitors
local notation "globalLaw" => warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors

set_option maxHeartbeats 800000 in
/-- A reserved physical branch has finite unweighted mass directly from
the bound on its closed selection weight. -/
theorem isFiniteMeasure_warmTransportReservedPhysicalBranch {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (a : B) (i : WarmTransportReservedSelection b T k a) : IsFiniteMeasure (physical q a i) := by
  let s := st[a]
  let t := warmTransportReservedTag b T k a i
  let fill := s.canonicalFreezeFill t.root
  let ν := s.warmTransportClosedSelectionReference t.frozen
  let W := s.warmTransportClosedSelectionWeight t.frozen v r reg clearance cap visitors fill q t.selection
  obtain ⟨D, hD, hBound⟩ := s.exists_warm_openRootPositiveBranchWeight_bound t v r reg clearance cap visitors fill hq hq₁
  refine ⟨?_⟩
  change (ν.withDensity W) univ < ∞
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _z, D ∂ν := by
      apply lintegral_mono
      intro z
      change s.warmTransportClosedSelectionWeight t.frozen v r reg clearance cap visitors fill q t.selection z ≤ D
      rw [← s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t z q]
      exact hBound _ _ _
    _ < ∞ := by rw [lintegral_const]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hD) (measure_lt_top _ _)

/-- Reindexing preserves the real absolute deviation under the original selected law. -/
theorem integral_warmTransportReservedObservedTerminalDeviation (α q d target : ℝ)
    {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    (∫ z, |(warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2).toReal / d - target|
        ∂globalLaw α q) =
      ∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r home U z).toReal / d - target|
        ∂warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q := by
  let g (z : Reserved) := |(warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2).toReal / d - target|
  have hObs : Measurable (fun z : Reserved ↦
      warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2) :=
    measurable_deletionSigmaFamily fun a ↦ measurable_deletionSigmaFamily
      (measurable_warmTransportReservedObservedTerminalCount b T k r hHome hU a)
  have hG : Measurable g := ((hObs.ennreal_toReal.div_const d).sub measurable_const).abs
  change (∫ z, g z ∂globalLaw α q) = _
  rw [← map_warmTransportReserveEnvironment b T k v r reg clearance cap visitors α q,
    integral_map (measurable_warmTransportReserveEnvironment b T k).aemeasurable hG.aestronglyMeasurable]
  simp only [g, warmTransportReservedObservedTerminalCount_reserveEnvironment]

set_option maxHeartbeats 800000 in
/-- Summing a nonnegative cost over the branches with a reserved root
is bounded by its full expectation under the reindexed law. -/
theorem sum_warmTransportReservedPhysicalBranch_lintegral_le (α q : ℝ)
    {g : Reserved → ℝ≥0∞} (hG : Measurable g) :
    (∑ a : B, (wholePeriodCanonicalNormalization b v T * ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)) *
      ∑ i : WarmTransportReservedSelection b T k a,
        ∫⁻ z, g ⟨a, .inr (.inr i), z⟩ ∂physical q a i) ≤ ∫⁻ z, g z ∂globalLaw α q := by
  rw [warmTransportReservedEnvironmentMeasure, lintegral_deletionSigmaEnvironment _ _ hG]
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul' le_rfl ?_
  let gA (p : WarmTransportReservedBranchRecord b T k a) := g ⟨a, p⟩
  have hA : Measurable gA := hG.comp (measurableEmbedding_deletionSigmaMk a).measurable
  change (∑ i : WarmTransportReservedSelection b T k a, ∫⁻ z, gA ⟨.inr (.inr i), z⟩ ∂physical q a i) ≤
    ∫⁻ p, gA p ∂branchLaw q a
  rw [warmTransportReservedBranchMeasure, lintegral_deletionSigmaEnvironment _ _ hA]
  simp only [one_mul, Fintype.sum_sum_type]
  exact le_add_left ((le_add_left le_rfl : _ ≤ _ + _))

set_option maxHeartbeats 900000 in
/-- The same comparison for a nonnegative real cost integrable on each
reserved physical branch and under the global selected law. -/
theorem sum_warmTransportReservedPhysicalBranch_integral_le (α q : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T)
    {g : Reserved → ℝ} (hG : Measurable g) (hNonneg : ∀ z, 0 ≤ g z)
    (hInt : Integrable g (globalLaw α q))
    (hBranch : ∀ (a : B) (i : WarmTransportReservedSelection b T k a),
      Integrable (fun z ↦ g ⟨a, .inr (.inr i), z⟩) (physical q a i)) :
    (∑ a : B, (wholePeriodCanonicalNormalization b v T * ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)).toReal *
      ∑ i : WarmTransportReservedSelection b T k a,
        ∫ z, g ⟨a, .inr (.inr i), z⟩ ∂physical q a i) ≤ ∫ z, g z ∂globalLaw α q := by
  let w (a : B) := wholePeriodCanonicalNormalization b v T * ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)
  let f (a : B) (i : WarmTransportReservedSelection b T k a) := ∫ z, g ⟨a, .inr (.inr i), z⟩ ∂physical q a i
  change (∑ a, (w a).toReal * ∑ i, f a i) ≤ _
  have hFac : (b.particles.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hW (a : B) : w a ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne')
      (ENNReal.inv_ne_top.mpr hFac)) (ENNReal.inv_ne_top.mpr hFac)) ENNReal.ofReal_ne_top
  have hF (a : B) (i : WarmTransportReservedSelection b T k a) : 0 ≤ f a i := integral_nonneg fun z ↦ hNonneg _
  have h := sum_warmTransportReservedPhysicalBranch_lintegral_le b T k v r reg clearance cap visitors α q hG.ennreal_ofReal
  have hEq (a : B) (i : WarmTransportReservedSelection b T k a) :
      (∫⁻ z, ENNReal.ofReal (g ⟨a, .inr (.inr i), z⟩) ∂physical q a i) = ENNReal.ofReal (f a i) :=
    (ofReal_integral_eq_lintegral_ofReal (hBranch a i) (Eventually.of_forall fun _ ↦ hNonneg _)).symm
  change (∑ a, w a * ∑ i, ∫⁻ z, ENNReal.ofReal (g ⟨a, .inr (.inr i), z⟩) ∂physical q a i) ≤ _ at h
  have hWeighted (a : B) : w a * (∑ i, ∫⁻ z, ENNReal.ofReal (g ⟨a, .inr (.inr i), z⟩) ∂physical q a i) =
      ENNReal.ofReal ((w a).toReal * ∑ i, f a i) := by
    simp only [hEq, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hF a i),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hW a)]
  simp_rw [hWeighted] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun i _ ↦ hF a i)),
    ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNonneg)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hNonneg)).mp h

end
end BoseEinstein
