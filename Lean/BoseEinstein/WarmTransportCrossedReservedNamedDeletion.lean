import BoseEinstein.WarmTransportGlobalNamedDeletion

/-! The exact reserved physical anchor in the uniform crossed-name law. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion
open private warmTransportCrossedOrbit_pairing from BoseEinstein.WarmTransportCrossedOrbitAggregate
open private nonempty_warmTransportCrossedRootNames warmTransportCrossedEndpointNameKernel_comp
  from BoseEinstein.WarmTransportCrossedEndpointLabelLaw
open private warmTransportNamedRawDeletion warmTransportNamedRawDeletion_relink warmTransportNamedRawDeletion_named
  from BoseEinstein.WarmTransportGlobalNamedDeletion

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

private def warmTransportReservedOfFreeTag : s.FreeRootTag :=
  s.warmTransportReserveRoot t.frozen t.selection ⟨⟨⟨t.root, t.root_unfrozen⟩, t.root_unselected⟩⟩

end OpenArmWholePeriodStitch

namespace WholePeriodCanonicalRawBranch

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Names" => CanonicalFreeMarks D ≃ In
local notation "root" => WholePeriodCanonicalRawBranch.warmTransportOriginalFreeRoot p
local notation "rootNames[" j "]" => {n : Names // n root = j}
local notation "K" => canonicalFreeAssignmentPairNames D p.1 p.2.1
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "named[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitNamed p cross n
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => (s).RootRemovedFreezeRecord F (t).root

/-- The canonical reserve is a physical incoming label, independent of the
original naming within the crossing orbit. -/
def warmTransportCrossedReservedAnchor : In :=
  ⟨((s).warmTransportReservedOfFreeTag t).root.val,
    (s).rootName_not_mem_recordedNames ((s).warmTransportReservedOfFreeTag t)⟩

local notation "j₀" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p

/-- In each actual raw branch, recognize whether the deleted original name
is the reserve selected by its closed physical section. -/
def warmTransportNamedIsReserved : Prop :=
  (t).root = ((s).warmTransportReservedOfFreeTag t).root

private theorem warmTransportNamedIsReserved_relink (a : p.Left) (c : p.Right) :
    (p.relink a c).warmTransportNamedIsReserved ↔ ((K) (a, c)).2 root = j₀ := by
  let u := p.crossedTag a c
  let h := p.rawFibre_stitch_eq a c
  let s' := p.crossedStitch a c
  have hCast {s₀ s₁ : OpenArmWholePeriodStitch b k} (h : s₀ = s₁) (u : s₀.FreeRootTag) :
      (h ▸ u).root = (s₁.warmTransportReservedOfFreeTag (h ▸ u)).root ↔
        u.root = (s₀.warmTransportReservedOfFreeTag u).root := by
    subst s₁
    rfl
  let u' : (wholePeriodCanonicalStitch b T k a.val c.val p.2.2.1).FreeRootTag := h ▸ u
  change (u'.root = ((wholePeriodCanonicalStitch b T k a.val c.val p.2.2.1).warmTransportReservedOfFreeTag u').root) ↔ _
  rw [show (u'.root = ((wholePeriodCanonicalStitch b T k a.val c.val p.2.2.1).warmTransportReservedOfFreeTag u').root) ↔
    u.root = (s'.warmTransportReservedOfFreeTag u).root from hCast h u, ← p.warmTransportCrossedFreeMark_root a c]
  have hReserve : (s'.warmTransportReservedOfFreeTag u).root = p.warmTransportCrossedFreeMark a c j₀ := rfl
  rw [hReserve]
  exact (p.warmTransportCrossedFreeMark a c).injective.eq_iff

theorem warmTransportNamedIsReserved_crossed (cross : In ≃ Out) (n : Names) :
    (p.relink (named[cross,n]).1 (named[cross,n]).2).warmTransportNamedIsReserved ↔ n root = j₀ := by
  rw [p.warmTransportNamedIsReserved_relink]
  have hn : ((K) ((named[cross,n]).1, (named[cross,n]).2)).2 = n :=
    congrArg Prod.snd ((K).apply_symm_apply (cross, n))
  rw [hn]

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P[" q "," cross "]" =>
  wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p (base[cross]).1 (base[cross]).2 q
local notation "hit[" cross "," home "," U "," j "]" =>
  p.warmTransportCrossedPhysicalTerminalEvent (base[cross]).1 (base[cross]).2 j r home U
local notation "summand[" q "," home "," U "," a "," c "]" =>
  wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors p a c q home U

/-- A single named crossed terminal law is the pushforward of the physical
hit at its assigned seam under the exact canonical remainder readout. -/
theorem warmTransportTerminalDeletionSummand_eq_crossedNamed (q : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (cross : In ≃ Out) (n : Names) :
    summand[q,home,U,(named[cross,n]).1,(named[cross,n]).2] =
      ((P[q,cross]).restrict hit[cross,home,U,n root]).map (p.warmTransportCrossedEndpointNameRead cross n) := by
  let a := (named[cross,n]).1
  let c := (named[cross,n]).2
  let φ := p.warmTransportCrossedOrbitRead cross n
  let f := wholePeriodCanonicalSplitTerminalRecord p a c
  let S := {z | (f z).1 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧ (f z).2 ∈ U}
  have hS : MeasurableSet S := f.measurable
    ((measurableSet_wholePeriodCanonicalRetainedRootSet b T k r p a c home hHome).prod hU)
  have hP : (P[q,cross]).map φ = wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q :=
    p.map_wholePeriodCanonicalTerminalSelectedRecord_crossedOrbit _ _ _ _
      (warmTransportCrossedOrbit_pairing p cross n) v r reg clearance cap visitors q
  have hPre : φ ⁻¹' S = hit[cross,home,U,n root] := p.warmTransportCrossedNamedTerminalEvent_eq_physical cross n r home U
  change ((wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q).restrict S).map
    (Prod.fst ∘ f) = _
  rw [← hP]
  erw [Measure.restrict_map φ.measurable hS, hPre, Measure.map_map f.measurable.fst φ.measurable]
  rfl

/-- Exactly the reserved physical label in the uniform original-name
deletion law of one crossed assignment. -/
def warmTransportCrossedReservedNamedMeasure (q : ℝ) (home U : Set X) (cross : In ≃ Out) : Measure Y :=
  p.warmTransportCrossedTerminalNameCount j₀ •
    (p.warmTransportCrossedEndpointNameKernel cross j₀ ∘ₘ (P[q,cross]).restrict hit[cross,home,U,j₀])

set_option maxHeartbeats 4300000 in
/-- Summing the original reserved names on a rooted canonical fibre gives
one reserve restriction at each crossing with the exact name count. -/
theorem sum_warmTransportReservedTerminalDeletionSummand_eq_crossed (q : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    (∑ a : p.Left, ∑ c : p.Right,
      if (p.relink a c).warmTransportNamedIsReserved then summand[q,home,U,a,c] else 0) =
      ∑ cross : In ≃ Out, p.warmTransportCrossedReservedNamedMeasure v r reg clearance cap visitors q home U cross := by
  let G (x : p.Left × p.Right) :=
    if (p.relink x.1 x.2).warmTransportNamedIsReserved then summand[q,home,U,x.1,x.2] else 0
  change (∑ a : p.Left, ∑ c : p.Right, G (a, c)) = _
  rw [← Fintype.sum_prod_type', ← ((K).symm).sum_comp G]
  erw [Fintype.sum_prod_type (fun x : (In ≃ Out) × Names ↦ G ((K).symm x))]
  refine Finset.sum_congr rfl fun cross _ ↦ ?_
  let f (n : Names) := ((P[q,cross]).restrict hit[cross,home,U,n root]).map (p.warmTransportCrossedEndpointNameRead cross n)
  have hG (n : Names) : G ((K).symm (cross, n)) = if n root = j₀ then f n else 0 := by
    change (if (p.relink (named[cross,n]).1 (named[cross,n]).2).warmTransportNamedIsReserved then
      summand[q,home,U,(named[cross,n]).1,(named[cross,n]).2] else 0) = _
    simp only [p.warmTransportNamedIsReserved_crossed, p.warmTransportTerminalDeletionSummand_eq_crossedNamed
      v r reg clearance cap visitors q hHome hU, f]
  simp_rw [hG]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  unfold warmTransportCrossedReservedNamedMeasure warmTransportCrossedTerminalNameCount
  erw [warmTransportCrossedEndpointNameKernel_comp p cross j₀ ((P[q,cross]).restrict hit[cross,home,U,j₀]), smul_smul]
  let _ := nonempty_warmTransportCrossedRootNames p j₀
  have hCard : (Fintype.card rootNames[j₀] : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.mul_inv_cancel hCard (ENNReal.natCast_ne_top _), one_smul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [f]
  rw [n.property]
  rfl

/-- The uniform original-name kernels on all nonreserved physical labels
of one crossing. -/
def warmTransportCrossedMovingNamedMeasure (q : ℝ) (home U : Set X) (cross : In ≃ Out) : Measure Y :=
  ∑ j ∈ (Finset.univ : Finset In).erase j₀,
    p.warmTransportCrossedTerminalNameCount j •
      (p.warmTransportCrossedEndpointNameKernel cross j ∘ₘ (P[q,cross]).restrict hit[cross,home,U,j])

theorem warmTransportCrossedTerminalLabelMeasure_eq_moving_add_reserved (q : ℝ) (home U : Set X) (cross : In ≃ Out) :
    p.warmTransportCrossedTerminalLabelMeasure v r reg clearance cap visitors q home U cross =
      p.warmTransportCrossedMovingNamedMeasure v r reg clearance cap visitors q home U cross +
        p.warmTransportCrossedReservedNamedMeasure v r reg clearance cap visitors q home U cross :=
  (Finset.sum_erase_add _ (fun j ↦ p.warmTransportCrossedTerminalNameCount j •
    (p.warmTransportCrossedEndpointNameKernel cross j ∘ₘ (P[q,cross]).restrict hit[cross,home,U,j]))
    (Finset.mem_univ j₀)).symm

end WholePeriodCanonicalRawBranch

section Global

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "B" => WarmTransportClosedBranch b
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "A" => wholePeriodCanonicalRecordAssignmentsEquiv b T k
local notation "N" => warmTransportReservedNamedRawEquiv (b := b) (T := T) (k := k)
local notation "mark" => wholePeriodCanonicalMarkWeight b
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "t[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "Name[" a "," i "]" => (st[a]).WarmTransportFreeRootCandidate (t[a,i]).frozen (t[a,i]).selection

private theorem warmTransportNamedIsReserved_iff (a : B) (i : J[a]) (n : Name[a,i]) :
    (N ⟨a, i, n⟩).warmTransportNamedIsReserved ↔ n = warmTransportReservedNamedRoot a i := by
  change n.val.val = (t[a,i]).root ↔ _
  exact ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ congrArg (fun m : Name[a,i] ↦ m.val.val) h⟩

set_option maxHeartbeats 5100000 in
/-- The crossed uniform-name reserve law is exactly the original global
one-reserved-mark law. The original probability budget therefore applies
after summing the crossed name multiplicities. -/
theorem warmTransportGlobalReservedNamedDeletion_eq_crossed (α q ρ : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    warmTransportGlobalReservedNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α q ρ home U =
      ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * wholePeriodCanonicalNormalization b v T) •
      ∑ i : Tag, mark α (rep i).2.2.1 •
        (∑ cross, (rep i).warmTransportCrossedReservedNamedMeasure v r reg clearance cap visitors q home U cross).map
          (Sigma.mk i) := by
  unfold warmTransportGlobalReservedNamedDeletion
  congr 1
  let G (p : Raw) := if p.warmTransportNamedIsReserved then
    mark α p.2.2.1 • warmTransportNamedRawDeletion v r reg clearance cap visitors q home U p else 0
  calc
    _ = ∑ p : Raw, G p := by
      rw [← (N).sum_comp G]
      simp only [Fintype.sum_sigma, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      refine (Finset.sum_eq_single (warmTransportReservedNamedRoot a i) (fun n _ hn ↦ ?_) (fun h ↦ ?_)).trans ?_
      · unfold G
        rw [ite_eq_right (fun h ↦ hn ((warmTransportNamedIsReserved_iff a i n).mp h))]
      · exact False.elim (h (Finset.mem_univ _))
      · unfold G
        rw [ite_eq_left ((warmTransportNamedIsReserved_iff a i _).mpr rfl)]
        exact congrArg (mark α a.2.2 • ·) (warmTransportNamedRawDeletion_named v r reg clearance cap visitors q home U a i _)
    _ = ∑ z, G (A z) := ((A).sum_comp G).symm
    _ = _ := by
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr (by ext i; simp only [Finset.mem_univ]) fun i _ ↦ ?_
      rw [← (rep i).sum_warmTransportReservedTerminalDeletionSummand_eq_crossed v r reg clearance cap visitors q hHome hU]
      have hI := (measurableEmbedding_deletionSigmaMk (E := WholePeriodCanonicalRemainderFibre b T k) i).measurable
      conv_rhs => rw [← Measure.sum_fintype, Measure.map_sum hI.aemeasurable, Measure.sum_fintype, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [← Measure.sum_fintype, Measure.map_sum hI.aemeasurable, Measure.sum_fintype, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change G ((rep i).relink a c) = _
      unfold G
      by_cases h : ((rep i).relink a c).warmTransportNamedIsReserved
      · rw [ite_eq_left h, ite_eq_left h, warmTransportNamedRawDeletion_relink v r reg clearance cap visitors q hHome hU i a c]
        rfl
      · rw [ite_eq_right h, ite_eq_right h, Measure.map_zero, smul_zero]

/-- The moving physical endpoint laws, carrying the original canonical
weights and the uniform compatible original-name kernels. -/
def warmTransportGlobalCrossedMovingNamedDeletion (α q ρ : ℝ) (home U : Set X) :
    Measure (WholePeriodCanonicalRemainder b T k) :=
  ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * wholePeriodCanonicalNormalization b v T) •
    ∑ i : Tag, mark α (rep i).2.2.1 •
      (∑ cross, (rep i).warmTransportCrossedMovingNamedMeasure v r reg clearance cap visitors q home U cross).map
        (Sigma.mk i)

/-- Exact terminal assembly with uniform compatible original-name kernels
on the moving labels and the original reserved contribution. -/
theorem warmTransportTerminalDeletionLaw_eq_crossedMoving_add_reserved (α q ρ : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q home U ρ =
      warmTransportGlobalCrossedMovingNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α q ρ home U +
        warmTransportGlobalReservedNamedDeletion v r reg clearance cap visitors α q ρ home U := by
  rw [warmTransportTerminalDeletionLaw_eq_crossedLabelMeasure b T k v r reg clearance cap visitors α q ρ home U hHome hU,
    warmTransportGlobalReservedNamedDeletion_eq_crossed v r reg clearance cap visitors α q ρ hHome hU]
  unfold warmTransportGlobalCrossedMovingNamedDeletion
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_add, ← Measure.map_add _ _ (measurableEmbedding_deletionSigmaMk i).measurable,
    ← Finset.sum_add_distrib]
  apply congrArg (fun M : Measure (WholePeriodCanonicalRemainderFibre b T k i) ↦
    mark α (rep i).2.2.1 • M.map (Sigma.mk i : WholePeriodCanonicalRemainderFibre b T k i →
      WholePeriodCanonicalRemainder b T k))
  exact Finset.sum_congr rfl fun cross _ ↦
    (rep i).warmTransportCrossedTerminalLabelMeasure_eq_moving_add_reserved v r reg clearance cap visitors q home U cross

end Global
end
end BoseEinstein
