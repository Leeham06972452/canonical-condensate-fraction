import BoseEinstein.WarmTransportCrossedHeldNamedAssembly

/-! The original weighted source on the crossed retained strata. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportNamedIsReserved_iff from BoseEinstein.WarmTransportCrossedReservedNamedDeletion
open private warmTransportCrossedOrbit_pairing from BoseEinstein.WarmTransportCrossedOrbitAggregate
open private selectedRecordCongr map_selectedRecordCongr from BoseEinstein.WarmTransportGlobalNamedDeletion

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ}

local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "B" => WarmTransportClosedBranch b
local notation "X" => Torus b.side
local notation "A" => wholePeriodCanonicalRecordAssignmentsEquiv b T k
local notation "N" => warmTransportReservedNamedRawEquiv (b := b) (T := T) (k := k)
local notation "In[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).1
local notation "Out[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).2.1
local notation "Cross[" i "]" => In[i] ≃ Out[i]
local notation "Name[" i "]" => CanonicalFreeMarks (rep i).recorded ≃ In[i]
local notation "Names[" i "]" => {n : Name[i] // n (rep i).warmTransportOriginalFreeRoot = (rep i).warmTransportCrossedReservedAnchor}
local notation "base[" i "," c "]" => (rep i).warmTransportCrossedOrbitRepresentative c
local notation "orbit[" i "," c "," n "]" => (rep i).warmTransportCrossedOrbitNamed c n
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "t[" a "," i "]" => warmTransportReservedTag b T k a i

/-- A crossed source carries a physical crossing and an original naming
that puts the distinguished original name at the reserved physical anchor. -/
abbrev WarmTransportCrossedReservedSourceIndex (b : Box) (T : Temperature) (k : ℕ) :=
  Σ i : WholePeriodCanonicalRecordTag b T k,
    let p := wholePeriodCanonicalRecordRepresentative b T k i
    let In := CanonicalAvailableAnchors p.recorded p.1
    let Out := CanonicalAvailableAnchors p.recorded p.2.1
    (In ≃ Out) × {n : CanonicalFreeMarks p.recorded ≃ In //
      n p.warmTransportOriginalFreeRoot = p.warmTransportCrossedReservedAnchor}

/-- Original selected physical sections where at least one free mark can
be reserved. -/
abbrev WarmTransportOriginalReservedSourceIndex (b : Box) (T : Temperature) (k : ℕ) :=
  Σ a : WarmTransportClosedBranch b, WarmTransportReservedSelection b T k a

local notation "Crossed" => WarmTransportCrossedReservedSourceIndex b T k
local notation "Original" => WarmTransportOriginalReservedSourceIndex b T k

private def warmTransportCrossedFullRawEquiv : (Σ i : Tag, Cross[i] × Name[i]) ≃ Raw :=
  (Equiv.sigmaCongrRight fun i ↦ (canonicalFreeAssignmentPairNames (rep i).recorded (rep i).1 (rep i).2.1).symm).trans A

local notation "E" => warmTransportCrossedFullRawEquiv (b := b) (T := T) (k := k)

private def warmTransportCrossedReservedRawEquiv : Crossed ≃ {p : Raw // p.warmTransportNamedIsReserved} := by
  let F := (Σ i : Tag, Cross[i] × Name[i])
  let e : Crossed ≃ {z : F // (E z).warmTransportNamedIsReserved} :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1, z.2.2.val⟩,
        ((rep z.1).warmTransportNamedIsReserved_crossed z.2.1 z.2.2.val).mpr z.2.2.property⟩
      invFun := fun z ↦ ⟨z.val.1, z.val.2.1, ⟨z.val.2.2,
        ((rep z.val.1).warmTransportNamedIsReserved_crossed z.val.2.1 z.val.2.2).mp z.property⟩⟩
      left_inv := by rintro ⟨i, c, n, hn⟩; rfl
      right_inv := by rintro ⟨⟨i, c, n⟩, hn⟩; rfl }
  exact e.trans (Equiv.subtypeEquiv E (fun _ ↦ Iff.rfl))

private def warmTransportOriginalReservedRawEquiv : Original ≃ {p : Raw // p.warmTransportNamedIsReserved} := by
  let D := WarmTransportReservedNamedIndex b T k
  let e : Original ≃ {z : D // z.2.2 = warmTransportReservedNamedRoot z.1 z.2.1} :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2, warmTransportReservedNamedRoot z.1 z.2⟩, rfl⟩
      invFun := fun z ↦ ⟨z.val.1, z.val.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨a, i, n⟩, hn⟩
        change n = warmTransportReservedNamedRoot a i at hn
        subst n
        rfl }
  exact e.trans (Equiv.subtypeEquiv N (fun z ↦ (warmTransportNamedIsReserved_iff z.1 z.2.1 z.2.2).symm))

/-- The compatible crossed names over the fixed reserve enumerate the
actual original reserved sections exactly once. -/
def warmTransportCrossedReservedSourceEquiv : Crossed ≃ Original :=
  warmTransportCrossedReservedRawEquiv.trans warmTransportOriginalReservedRawEquiv.symm

local notation "M" => warmTransportCrossedReservedSourceEquiv (b := b) (T := T) (k := k)

private theorem warmTransportCrossedReservedSourceEquiv_raw (z : Crossed) :
    N ⟨(M z).1, (M z).2, warmTransportReservedNamedRoot (M z).1 (M z).2⟩ =
      (rep z.1).relink (orbit[z.1,z.2.1,z.2.2.val]).1 (orbit[z.1,z.2.1,z.2.2.val]).2 :=
  congrArg Subtype.val (warmTransportOriginalReservedRawEquiv.apply_symm_apply (warmTransportCrossedReservedRawEquiv z))

theorem warmTransportCrossedReservedSourceEquiv_mark (z : Crossed) : (M z).1.2.2 = (rep z.1).2.2.1 := by
  have h := congrArg (fun p : Raw ↦ p.2.2.1) (warmTransportCrossedReservedSourceEquiv_raw z)
  exact h

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P[" q "," i "," c "]" =>
  wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors (rep i) (base[i,c]).1 (base[i,c]).2 q
local notation "R[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i

private def warmTransportRawSelected (q : ℝ) (p : Raw) : Measure (p.stitch.PhysicalFreezeBranchRecord p.tag.frozen) :=
  p.stitch.warmTransportPhysicalClosedRecordLaw p.tag.frozen v r reg clearance cap visitors
    (p.stitch.canonicalFreezeFill p.tag.root) q p.tag.selection

private theorem warmTransportRawSelected_relink (q : ℝ) (i : Tag) (a : (rep i).Left) (c : (rep i).Right) :
    (wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors (rep i) a c q).map
        (selectedRecordCongr ((rep i).rawFibre_stitch_eq a c) ((rep i).crossedTag a c)) =
      warmTransportRawSelected v r reg clearance cap visitors q ((rep i).relink a c) := by
  let p := rep i
  let s := p.crossedStitch a c
  let t := p.crossedTag a c
  let P₀ := s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors
    (s.canonicalFreezeFill t.root) q t.selection
  have hSelected : wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q = P₀ := by
    rw [wholePeriodCanonicalTerminalSelectedRecord_eq_closed]
    unfold P₀ OpenArmWholePeriodStitch.warmTransportPhysicalClosedRecordLaw
    congr 1
  rw [hSelected]
  exact map_selectedRecordCongr v r reg clearance cap visitors (p.rawFibre_stitch_eq a c) t q

private theorem warmTransportRawSelected_reserved (q : ℝ) (a : B) (i : J[a]) :
    warmTransportRawSelected v r reg clearance cap visitors q (N ⟨a, i, warmTransportReservedNamedRoot a i⟩) = R[q,a,i] :=
  rfl

set_option maxHeartbeats 2700000 in
/-- The actual crossed closed record is measure preserving to the
corresponding original reserved physical section. -/
theorem exists_measurePreserving_warmTransportCrossedReservedSource (q : ℝ) (z : Crossed) :
    ∃ e : ((rep z.1).crossedStitch (base[z.1,z.2.1]).1 (base[z.1,z.2.1]).2).PhysicalFreezeBranchRecord
        (rep z.1).tag.frozen ≃ᵐ (st[(M z).1]).PhysicalFreezeBranchRecord (t[(M z).1,(M z).2]).frozen,
      MeasurePreserving e (P[q,z.1,z.2.1]) (R[q,(M z).1,(M z).2]) := by
  let i := z.1
  let c := z.2.1
  let n := z.2.2.val
  let p := rep i
  let a' := (orbit[i,c,n]).1
  let c' := (orbit[i,c,n]).2
  let φ := p.warmTransportCrossedOrbitRead c n
  have hMap : (P[q,i,c]).map φ = wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a' c' q :=
    p.map_wholePeriodCanonicalTerminalSelectedRecord_crossedOrbit _ _ _ _
      (warmTransportCrossedOrbit_pairing p c n) v r reg clearance cap visitors q
  let e := selectedRecordCongr (p.rawFibre_stitch_eq a' c') (p.crossedTag a' c')
  have hMap' : ((P[q,i,c]).map φ).map e = warmTransportRawSelected v r reg clearance cap visitors q (p.relink a' c') := by
    rw [hMap]
    exact warmTransportRawSelected_relink v r reg clearance cap visitors q i a' c'
  let C (p : Raw) := p.stitch.PhysicalFreezeBranchRecord p.tag.frozen
  let p' := N ⟨(M z).1, (M z).2, warmTransportReservedNamedRoot (M z).1 (M z).2⟩
  have hEq : p.relink a' c' = p' := (warmTransportCrossedReservedSourceEquiv_raw z).symm
  have hPres : ∃ ψ : _ ≃ᵐ C (p.relink a' c'),
      MeasurePreserving ψ (P[q,i,c]) (warmTransportRawSelected v r reg clearance cap visitors q (p.relink a' c')) := by
    refine ⟨φ.trans e, (φ.trans e).measurable, ?_⟩
    erw [← Measure.map_map e.measurable φ.measurable]
    exact hMap'
  change ∃ ψ : _ ≃ᵐ C p',
    MeasurePreserving ψ (P[q,i,c]) (warmTransportRawSelected v r reg clearance cap visitors q p')
  exact hEq ▸ hPres

/-- The raw crossed source mass is the exact raw original reserved section mass. -/
theorem warmTransportCrossedReservedSource_univ (q : ℝ) (z : Crossed) :
    P[q,z.1,z.2.1] univ = R[q,(M z).1,(M z).2] univ := by
  obtain ⟨e, he⟩ := exists_measurePreserving_warmTransportCrossedReservedSource v r reg clearance cap visitors q z
  rw [← he.map_eq]
  erw [Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ]
  rfl

end
end BoseEinstein
