import BoseEinstein.WarmTransportReservedEnvironment

/-! The reserved-root sections keep the original observed count and normalization. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 170000

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "B" => WarmTransportClosedBranch b
local notation "X" => Torus b.side
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "J[" a "]" => WarmTransportReservedBranchIndex b T k a
local notation "Record[" a "]" => WarmTransportReservedSectionRecord b T k a
local notation "Reserved" => WarmTransportReservedEnvironment b T k
local notation "Closed" => WarmTransportClosedEnvironment b T k

open private warmTransportReserveSelected from BoseEinstein.WarmTransportReservedEnvironment

/-- The measured terminal count on each section of the reserved environment. -/
def warmTransportReservedObservedTerminalCount (r : ℝ) (home U : Set X) (a : B) :
    ∀ j : J[a], Record[a] j → ℝ≥0∞
  | .inl _, _ => 0
  | .inr (.inl _), _ => 0
  | .inr (.inr i), z =>
    let t := warmTransportReservedTag b T k a i
    (st[a]).warmTransportObservedTerminalCount t.frozen r t.selection home U z

theorem measurable_warmTransportReservedObservedTerminalCount (r : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (a : B) (j : J[a]) :
    Measurable (warmTransportReservedObservedTerminalCount b T k r home U a j) := by
  rcases j with j | j | j
  · exact measurable_const
  · exact measurable_const
  · let t := warmTransportReservedTag b T k a j
    exact (st[a]).measurable_warmTransportObservedTerminalCount t.frozen r t.selection hHome hU

/-- A section with no available free name has zero original observed count
at every physical record. Reserving a name leaves the observed count itself unchanged. -/
theorem warmTransportReservedObservedTerminalCount_reserveEnvironment (r : ℝ) (home U : Set X) (z : Closed) :
    let p := warmTransportReserveEnvironment b T k z
    warmTransportReservedObservedTerminalCount b T k r home U p.1 p.2.1 p.2.2 =
      warmTransportEnvironmentObservedTerminalCount b T k r home U z := by
  obtain ⟨a, z | ⟨i, z⟩⟩ := z
  · rfl
  · let obs (p : WarmTransportReservedBranchRecord b T k a) :=
      warmTransportReservedObservedTerminalCount b T k r home U a p.1 p.2
    by_cases h : Nonempty (WarmTransportFreeRootCandidate b T k a i)
    · have hMap : warmTransportReserveSelected b T k a ⟨i, z⟩ = ⟨.inr (.inr ⟨i, h⟩), z⟩ := dite_eq_left h
      exact congrArg obs hMap
    · have hMap : warmTransportReserveSelected b T k a ⟨i, z⟩ = ⟨.inr (.inl ⟨i, h⟩), z⟩ := dite_eq_right h
      exact (congrArg obs hMap).trans
        ((st[a]).warmTransportObservedTerminalCount_eq_zero_of_no_free_root i.1.val r i.2 h home U z).symm

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "sectionLaw" => warmTransportReservedSectionMeasure b T k v r reg clearance cap visitors
local notation "branchLaw" => warmTransportReservedBranchMeasure b T k v r reg clearance cap visitors
local notation "globalLaw" => warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors

/-- Every measurable score of the observed count keeps its physical expectation. -/
theorem lintegral_warmTransportReservedObservedTerminalCount (α q : ℝ)
    {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U)
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ z, Φ (warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2)
        ∂globalLaw α q) = wholePeriodCanonicalObservedMoment b T k v r reg clearance cap visitors α q home U Φ := by
  have hObs : Measurable (fun z : Reserved ↦
      warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2) :=
    measurable_deletionSigmaFamily fun a ↦ measurable_deletionSigmaFamily
      (measurable_warmTransportReservedObservedTerminalCount b T k r hHome hU a)
  have hScore : Measurable (fun z : Reserved ↦ Φ
      (warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2)) := hΦ.comp hObs
  rw [← map_warmTransportReserveEnvironment b T k v r reg clearance cap visitors α q,
    lintegral_map hScore (measurable_warmTransportReserveEnvironment b T k)]
  simp_rw [warmTransportReservedObservedTerminalCount_reserveEnvironment]
  exact lintegral_warmTransportClosedEnvironment_observed_eq_moment b T k v r reg clearance cap visitors α q hHome hU hΦ

theorem sum_warmTransportReservedSectionMeasure_univ
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) (a : B) :
    (∑ j : J[a], sectionLaw q a j univ) = fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2) a.1 a.2.1 univ := by
  calc
    _ = branchLaw q a univ := by
      rw [warmTransportReservedBranchMeasure, deletionSigmaEnvironment_univ]
      simp only [one_mul]
    _ = _ := by
      rw [← map_warmTransportReserveBranch b T k v r reg clearance cap visitors q a,
        Measure.map_apply (measurable_warmTransportReserveBranch b T k a) MeasurableSet.univ, preimage_univ]
      exact warmTransportClosedBranchMeasure_univ b T k v r reg clearance cap visitors
        hRange hr hε hq hq₁ hScale hSmall hMean a

theorem isProbabilityMeasure_warmTransportReservedEnvironmentMeasure
    (hZ : 0 < interactionPartitionFunction b v T)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {α ε q : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) : IsProbabilityMeasure (globalLaw α q) := by
  have h := isProbabilityMeasure_warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors
    hZ hRange hr hα hα₁ hε hq hq₁ hScale hSmall hMean
  rw [← map_warmTransportReserveEnvironment b T k v r reg clearance cap visitors α q]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_warmTransportReserveEnvironment b T k).aemeasurable).mpr h

/-- The sum of raw section masses with the original canonical weights is one. -/
theorem sum_weighted_warmTransportReservedSectionMeasure_univ
    (hZ : 0 < interactionPartitionFunction b v T)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {α ε q : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) :
    (∑ a : B, (wholePeriodCanonicalNormalization b v T *
      ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)) * (∑ j : J[a], sectionLaw q a j univ)) = 1 := by
  have h := (isProbabilityMeasure_warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors
    hZ hRange hr hα hα₁ hε hq hq₁ hScale hSmall hMean).measure_univ
  simpa only [warmTransportReservedEnvironmentMeasure, warmTransportReservedBranchMeasure,
    deletionSigmaEnvironment_univ, one_mul] using h

local notation "physical" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors

/-- On a positive finite section the normalized physical branch is a
probability law, and multiplying by its original section and canonical
masses recovers the unweighted and weighted physical laws. -/
theorem warmTransportReservedPhysicalBranch_normalization (α q : ℝ) (a : B)
    (i : WarmTransportReservedSelection b T k a)
    (hPos : physical q a i univ ≠ 0) (hFinite : physical q a i univ ≠ ∞) :
    let mass := physical q a i univ
    let ν := mass⁻¹ • physical q a i
    let w := wholePeriodCanonicalNormalization b v T * ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)
    IsProbabilityMeasure ν ∧ mass • ν = physical q a i ∧ (w * mass) • ν = w • physical q a i := by
  intro mass ν w
  have hUnweighted : mass • ν = physical q a i := by
    change mass • (mass⁻¹ • physical q a i) = _
    rw [smul_smul, ENNReal.mul_inv_cancel hPos hFinite, one_smul]
  refine ⟨⟨?_⟩, hUnweighted, ?_⟩
  · change (mass⁻¹ • physical q a i) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hPos hFinite]
  · rw [← smul_smul, hUnweighted]

end
end BoseEinstein
