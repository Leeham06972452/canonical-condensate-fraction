import BoseEinstein.WarmTransportReservedRoot

/-! The exact selected physical law with one original root reserved whenever possible. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 170000

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "B" => WarmTransportClosedBranch b
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "Index[" a "]" => WarmTransportClosedSelectionIndex b T k a
local notation "J[" a "]" => WarmTransportReservedBranchIndex b T k a
local notation "Record[" a "]" => WarmTransportReservedSectionRecord b T k a

instance instMeasurableSpaceWarmTransportReservedSectionRecord (a : B) (j : J[a]) :
    MeasurableSpace (Record[a] j) :=
  match j with
  | .inl _ => inferInstanceAs (MeasurableSpace (st[a]).LiftedFreezeSample)
  | .inr (.inl i) => inferInstanceAs (MeasurableSpace ((st[a]).PhysicalFreezeBranchRecord i.val.1.val))
  | .inr (.inr i) => inferInstanceAs (MeasurableSpace ((st[a]).PhysicalFreezeBranchRecord
      (warmTransportReservedTag b T k a i).frozen))

abbrev WarmTransportReservedBranchRecord (a : B) := Σ j : J[a], Record[a] j

abbrev WarmTransportReservedEnvironment := Σ a : B, WarmTransportReservedBranchRecord b T k a

local notation "Out[" a "]" => WarmTransportReservedBranchRecord b T k a
local notation "Selected[" a "]" => WarmTransportClosedSelectionRecord b T k a
local notation "In[" a "]" => WarmTransportClosedBranchRecord b T k a
local notation "available[" a "]" => fun i ↦ Nonempty (WarmTransportFreeRootCandidate b T k a i)

private def warmTransportReserveSelected (a : B) (p : Selected[a]) : Out[a] :=
  if h : available[a] p.1 then ⟨.inr (.inr ⟨p.1, h⟩), p.2⟩
  else ⟨.inr (.inl ⟨p.1, h⟩), p.2⟩

private theorem measurable_warmTransportReserveSelected (a : B) :
    Measurable (warmTransportReserveSelected b T k a) := by
  apply measurable_deletionSigmaFamily
  intro i
  by_cases h : available[a] i
  · simpa only [warmTransportReserveSelected, h, dite_true] using
      (measurableEmbedding_deletionSigmaMk (.inr (.inr ⟨i, h⟩) : J[a])).measurable
  · simpa only [warmTransportReserveSelected, h, dite_false] using
      (measurableEmbedding_deletionSigmaMk (.inr (.inl ⟨i, h⟩) : J[a])).measurable

/-- Reserve one free original name from the discrete selection tags, keeping
the full physical record in all three sections. -/
def warmTransportReserveBranch (a : B) : In[a] → Out[a] :=
  Sum.elim (fun z ↦ ⟨.inl (), z⟩) (warmTransportReserveSelected b T k a)

theorem measurable_warmTransportReserveBranch (a : B) : Measurable (warmTransportReserveBranch b T k a) :=
  (measurableEmbedding_deletionSigmaMk (.inl () : J[a])).measurable.sumElim
    (measurable_warmTransportReserveSelected b T k a)

def warmTransportReserveEnvironment (z : WarmTransportClosedEnvironment b T k) :
    WarmTransportReservedEnvironment b T k :=
  ⟨z.1, warmTransportReserveBranch b T k z.1 z.2⟩

theorem measurable_warmTransportReserveEnvironment : Measurable (warmTransportReserveEnvironment b T k) :=
  measurable_deletionSigmaFamily fun a ↦ (measurableEmbedding_deletionSigmaMk a).measurable.comp
    (measurable_warmTransportReserveBranch b T k a)

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

/-- The unweighted physical law on a selected branch with a reserved root. -/
def warmTransportReservedPhysicalBranch (q : ℝ) (a : B) (i : WarmTransportReservedSelection b T k a) :
    Measure (Record[a] (.inr (.inr i))) :=
  let t := warmTransportReservedTag b T k a i
  (st[a]).warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors
    ((st[a]).canonicalFreezeFill t.root) q t.selection

def warmTransportReservedSectionMeasure (q : ℝ) (a : B) : ∀ j : J[a], Measure (Record[a] j)
  | .inl _ => if Nonempty (st[a]).Active then 0 else (st[a]).fullyLiftedFreezeMeasure v
  | .inr (.inl i) => if h : Nonempty (st[a]).Active then
      (st[a]).warmTransportPhysicalClosedRecordLaw i.val.1.val v r reg clearance cap visitors
        ((st[a]).canonicalFreezeFill h.some) q i.val.2
    else 0
  | .inr (.inr i) => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i

local notation "sectionLaw" => warmTransportReservedSectionMeasure b T k v r reg clearance cap visitors
local notation "closedLaw" => warmTransportClosedBranchMeasure b T k v r reg clearance cap visitors

def warmTransportReservedBranchMeasure (q : ℝ) (a : B) : Measure (Out[a]) :=
  deletionSigmaEnvironment (fun _ ↦ 1) (sectionLaw q a)

def warmTransportReservedEnvironmentMeasure (α q : ℝ) : Measure (WarmTransportReservedEnvironment b T k) :=
  deletionSigmaEnvironment
    (fun a : B ↦ wholePeriodCanonicalNormalization b v T *
      ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2))
    (warmTransportReservedBranchMeasure b T k v r reg clearance cap visitors q)

private theorem deletionSigmaEnvironment_apply_on_fibres {A : Type*} {E : A → Type*}
    [Fintype A] [∀ a, MeasurableSpace (E a)] (w : A → ℝ≥0∞) (ν : ∀ a, Measure (E a))
    {S : Set (Σ a, E a)} (hS : MeasurableSet S) :
    deletionSigmaEnvironment w ν S = ∑ a, w a * ν a (Sigma.mk a ⁻¹' S) := by
  rw [deletionSigmaEnvironment, Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurableEmbedding_deletionSigmaMk _).measurable hS]

set_option maxHeartbeats 1200000 in
/-- Each marked branch is reindexed once, preserving both its physical record
and its original unweighted measure. -/
theorem map_warmTransportReserveBranch (q : ℝ) (a : B) :
    (closedLaw q a).map (warmTransportReserveBranch b T k a) =
      warmTransportReservedBranchMeasure b T k v r reg clearance cap visitors q a := by
  ext S hS
  rw [Measure.map_apply (measurable_warmTransportReserveBranch b T k a) hS,
    warmTransportReservedBranchMeasure, deletionSigmaEnvironment_apply_on_fibres _ _ hS]
  simp only [one_mul, Fintype.sum_sum_type]
  unfold warmTransportClosedBranchMeasure
  have hPre := hS.preimage (measurable_warmTransportReserveBranch b T k a)
  by_cases h : Nonempty (st[a]).Active
  · rw [dite_eq_left h, Measure.map_apply measurable_inr hPre,
      deletionSigmaEnvironment_apply_on_fibres _ _ (hPre.preimage measurable_inr)]
    simp only [one_mul, warmTransportReservedSectionMeasure, h, dite_true, ite_true,
      Measure.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add]
    let W (i : Index[a]) :=
      (st[a]).warmTransportPhysicalClosedRecordLaw i.1.val v r reg clearance cap visitors
        ((st[a]).canonicalFreezeFill h.some) q i.2
        ((fun z ↦ (⟨i, z⟩ : Selected[a])) ⁻¹'
          (Sum.inr ⁻¹' (warmTransportReserveBranch b T k a ⁻¹' S)))
    change (∑ i, W i) = _
    let e := Equiv.sumCompl (available[a])
    rw [← e.sum_comp W, Fintype.sum_sum_type, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hFree := i.property
      simp only [e, Equiv.sumCompl_apply_inr, W, preimage, mem_ofPred_eq,
        warmTransportReserveBranch, Sum.elim_inr, warmTransportReserveSelected, hFree, dite_false]
    · apply Finset.sum_congr rfl
      intro i _
      have hFree := i.property
      simp only [e, Equiv.sumCompl_apply_inl, W, preimage, mem_ofPred_eq,
        warmTransportReserveBranch, Sum.elim_inr, warmTransportReserveSelected, hFree, dite_true]
      rfl
  · rw [dite_eq_right h, Measure.map_apply measurable_inl hPre]
    have : IsEmpty (WarmTransportReservedSelection b T k a) := ⟨fun i ↦
      i.property.elim (fun j ↦ h ⟨j.val.val⟩)⟩
    simp only [warmTransportReservedSectionMeasure, h, dite_false, ite_false, Measure.coe_zero, Pi.zero_apply,
      Finset.sum_const_zero, Finset.sum_of_isEmpty, add_zero]
    simp only [Fintype.sum_unique]
    rfl

set_option maxHeartbeats 800000 in
/-- Reserving the original free name preserves the selected physical law
with its original canonical weights. -/
theorem map_warmTransportReserveEnvironment (α q : ℝ) :
    (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q).map
        (warmTransportReserveEnvironment b T k) =
      warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors α q := by
  ext S hS
  rw [Measure.map_apply (measurable_warmTransportReserveEnvironment b T k) hS,
    warmTransportClosedEnvironmentMeasure, warmTransportReservedEnvironmentMeasure,
    deletionSigmaEnvironment_apply_on_fibres _ _ (hS.preimage (measurable_warmTransportReserveEnvironment b T k)),
    deletionSigmaEnvironment_apply_on_fibres _ _ hS]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← map_warmTransportReserveBranch b T k v r reg clearance cap visitors q a,
    Measure.map_apply (measurable_warmTransportReserveBranch b T k a)
      (hS.preimage (measurableEmbedding_deletionSigmaMk a).measurable)]
  rfl

end
end BoseEinstein
