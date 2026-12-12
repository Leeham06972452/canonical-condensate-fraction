import BoseEinstein.WarmTransportCanonicalClosedMass
import BoseEinstein.DeletionTransportSigmaEnvironment

/-! The probability law of the full selected canonical physical record,
sampled before any terminal label is distinguished. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 170000

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "Perm" => Equiv.Perm (Fin b.particles)

/-- The marked two-cut branch before its physical record is sampled. -/
abbrev WarmTransportClosedBranch := Perm × Perm × (Fin b.particles → Bool)

local notation "B" => WarmTransportClosedBranch b
local notation "st[" a "]" => wholePeriodCanonicalStitch b T k (Prod.fst a) (Prod.fst (Prod.snd a)) (Prod.snd (Prod.snd a))
local notation "Tags[" a "]" => (Finset.univ : Finset (st[a]).Active).powerset

abbrev WarmTransportClosedSelectionIndex (a : B) := Σ F : Tags[a], RemainingArm F.val → Bool

local notation "Index[" a "]" => WarmTransportClosedSelectionIndex b T k a

abbrev WarmTransportClosedSelectionRecord (a : B) :=
  Σ i : Index[a], (st[a]).PhysicalFreezeBranchRecord i.1.val

abbrev WarmTransportClosedBranchRecord (a : B) :=
  (st[a]).LiftedFreezeSample ⊕ WarmTransportClosedSelectionRecord b T k a

abbrev WarmTransportClosedEnvironment :=
  Σ a : B, WarmTransportClosedBranchRecord b T k a

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

/-- Select the actual freeze and positive-selection tags on a marked
two-cut branch. With no active marks, the original branch goes to the
component carrying no terminal labels. -/
def warmTransportClosedBranchMeasure (q : ℝ) (a : B) :
    Measure (WarmTransportClosedBranchRecord b T k a) :=
  if h : Nonempty (st[a]).Active then
    (deletionSigmaEnvironment (fun _ : Index[a] ↦ 1) (fun i ↦
      (st[a]).warmTransportPhysicalClosedRecordLaw i.1.val v r reg clearance cap visitors
        ((st[a]).canonicalFreezeFill h.some) q i.2)).map Sum.inr
  else ((st[a]).fullyLiftedFreezeMeasure v).map Sum.inl

local notation "branch" => warmTransportClosedBranchMeasure b T k v r reg clearance cap visitors

/-- The measured canonical selected environment, with the original
partition, permutation, and Bernoulli weights. -/
def warmTransportClosedEnvironmentMeasure (α q : ℝ) : Measure (WarmTransportClosedEnvironment b T k) :=
  deletionSigmaEnvironment
    (fun a : B ↦ wholePeriodCanonicalNormalization b v T *
      ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2))
    (branch q)

local notation "X" => Torus b.side
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors

theorem warmTransportClosedBranchMeasure_univ
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) (a : B) :
    branch q a univ = fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2) a.1 a.2.1 univ := by
  unfold warmTransportClosedBranchMeasure
  split_ifs with h
  · rw [Measure.map_apply measurable_inr MeasurableSet.univ, preimage_univ, deletionSigmaEnvironment_univ]
    simp only [one_mul, Fintype.sum_sigma]
    exact wholePeriodCanonicalClosedSelectedMass_eq_twoCut b T k v r reg clearance cap visitors
      hRange hr hε hq hq₁ hScale hSmall hMean a.1 a.2.1 a.2.2 ((st[a]).canonicalFreezeFill h.some)
  · rw [Measure.map_apply measurable_inl MeasurableSet.univ, preimage_univ]
    exact (st[a]).fullyLiftedFreezeMeasure_univ_eq_fixedTwoCut v

set_option maxHeartbeats 2100000 in
/-- The actual selected environment is a probability measure before
choosing a root or conditioning on route acceptance. -/
theorem isProbabilityMeasure_warmTransportClosedEnvironmentMeasure
    (hZ : 0 < interactionPartitionFunction b v T)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {α ε q : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) :
    IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q) := by
  refine isProbabilityMeasure_deletionSigmaEnvironment _ _ ?_
  simp_rw [warmTransportClosedBranchMeasure_univ b T k v r reg clearance cap visitors hRange hr
    hε hq hq₁ hScale hSmall hMean, mul_assoc, ← Finset.mul_sum, Fintype.sum_prod_type]
  exact wholePeriodCanonicalNormalization_mul_markedTwoCutMass b v T hZ hα hα₁

end
end BoseEinstein
