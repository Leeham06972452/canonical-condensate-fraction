import BoseEinstein.WarmTransportCrossedHeldDeletionLoss
import BoseEinstein.WarmTransportReservedHeldRefinement

/-! The original named terminal deletion on the reserved physical sections. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion
open private wholePeriodCanonicalTerminalDeletionSummand_event from BoseEinstein.WarmTransportTerminalSummandMass

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ}

local notation "X" => Torus b.side
local notation "B" => WarmTransportClosedBranch b
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "t[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "Name[" a "," i "]" => (st[a]).WarmTransportFreeRootCandidate (t[a,i]).frozen (t[a,i]).selection

/-- An original named deletion chooses one of the free marks in an actual
reserved physical section. -/
abbrev WarmTransportReservedNamedIndex (b : Box) (T : Temperature) (k : ℕ) :=
  Σ a : WarmTransportClosedBranch b, Σ i : WarmTransportReservedSelection b T k a,
    (warmTransportClosedStitch b T k a).WarmTransportFreeRootCandidate
      (warmTransportReservedTag b T k a i).frozen (warmTransportReservedTag b T k a i).selection

local notation "Named" => WarmTransportReservedNamedIndex b T k

def warmTransportReservedNamedRawEquiv : Named ≃ Raw where
  toFun z := ⟨z.1.1, z.1.2.1, z.1.2.2, ⟨(t[z.1,z.2.1]).frozen,
    (t[z.1,z.2.1]).selection, z.2.2.val.val, z.2.2.val.property, z.2.2.property⟩⟩
  invFun p := by
    let a : B := (p.1, p.2.1, p.2.2.1)
    let t : (st[a]).FreeRootTag := p.tag
    let n : (st[a]).WarmTransportFreeRootCandidate t.frozen t.selection :=
      ⟨⟨t.root, t.root_unfrozen⟩, t.root_unselected⟩
    exact ⟨a, ⟨⟨⟨⟨t.frozen, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, t.selection⟩, ⟨n⟩⟩, n⟩⟩
  left_inv := by
    rintro ⟨⟨a, c, m⟩, ⟨⟨⟨⟨F, hF⟩, sel⟩, hn⟩, n⟩⟩
    rfl
  right_inv := by
    rintro ⟨a, c, m, ⟨F, sel, root, hF, hS⟩⟩
    rfl

local notation "N" => warmTransportReservedNamedRawEquiv (b := b) (T := T) (k := k)
local notation "A" => wholePeriodCanonicalRecordAssignmentsEquiv b T k

private def selectedRecordCongr {s s' : OpenArmWholePeriodStitch b k}
    (h : s = s') (t : s.FreeRootTag) :
    s.PhysicalFreezeBranchRecord t.frozen ≃ᵐ s'.PhysicalFreezeBranchRecord (h ▸ t).frozen := by
  subst s'
  exact MeasurableEquiv.refl _

private theorem selectedRecordCongr_preimage_terminal {s s' : OpenArmWholePeriodStitch b k}
    (h : s = s') (t : s.FreeRootTag) (r : ℝ) (home U : Set X) :
    selectedRecordCongr h t ⁻¹'
      s'.warmTransportClosedTerminalEvent (h ▸ t).frozen r home U ⟨(h ▸ t).root, (h ▸ t).root_unfrozen⟩ =
      s.warmTransportClosedTerminalEvent t.frozen r home U ⟨t.root, t.root_unfrozen⟩ := by
  subst s'
  rfl

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

private theorem map_selectedRecordCongr {s s' : OpenArmWholePeriodStitch b k}
    (h : s = s') (t : s.FreeRootTag) (q : ℝ) :
    (s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors
      (s.canonicalFreezeFill t.root) q t.selection).map (selectedRecordCongr h t) =
    s'.warmTransportPhysicalClosedRecordLaw (h ▸ t).frozen v r reg clearance cap visitors
      (s'.canonicalFreezeFill (h ▸ t).root) q (h ▸ t).selection := by
  subst s'
  exact Measure.map_id

local notation "C[" p "]" => (WholePeriodCanonicalRawBranch.stitch p).PhysicalFreezeBranchRecord
  (WholePeriodCanonicalRawBranch.tag p).frozen

private def warmTransportNamedAssignmentRead (i : Tag) (a : (rep i).Left) (c : (rep i).Right) :
    C[(rep i).relink a c] → Rem :=
  Sigma.mk i ∘ Prod.fst ∘ wholePeriodCanonicalSplitTerminalRecord (rep i) a c ∘
    (selectedRecordCongr ((rep i).rawFibre_stitch_eq a c) ((rep i).crossedTag a c)).symm

private theorem measurable_warmTransportNamedAssignmentRead (i : Tag) (a : (rep i).Left) (c : (rep i).Right) :
    Measurable (warmTransportNamedAssignmentRead i a c) :=
  (measurableEmbedding_deletionSigmaMk i).measurable.comp <| measurable_fst.comp <|
    (wholePeriodCanonicalSplitTerminalRecord (rep i) a c).measurable.comp <|
      (selectedRecordCongr ((rep i).rawFibre_stitch_eq a c) ((rep i).crossedTag a c)).symm.measurable

/-- Erase the named physical mark and relink the rest into the same
canonical remainder used by the original terminal deletion law. -/
def warmTransportNamedRawRead (p : Raw) : C[p] → Rem :=
  let z := (A).symm p
  (A).apply_symm_apply p ▸ warmTransportNamedAssignmentRead z.1 z.2.1 z.2.2

private theorem warmTransportNamedRawRead_relink (i : Tag) (a : (rep i).Left) (c : (rep i).Right) :
    warmTransportNamedRawRead ((rep i).relink a c) = warmTransportNamedAssignmentRead i a c := by
  change warmTransportNamedRawRead (A ⟨i, a, c⟩) = _
  let f (z : Σ i : Tag, (rep i).Left × (rep i).Right) : C[A z] → Rem :=
    warmTransportNamedAssignmentRead z.1 z.2.1 z.2.2
  have h (z : Σ i : Tag, (rep i).Left × (rep i).Right) (hz : z = ⟨i, a, c⟩) :
      (congrArg (A) hz ▸ f z : C[A ⟨i, a, c⟩] → Rem) = f ⟨i, a, c⟩ := by
    subst z
    rfl
  exact h _ ((A).symm_apply_apply ⟨i, a, c⟩)

theorem measurable_warmTransportNamedRawRead (p : Raw) : Measurable (warmTransportNamedRawRead p) := by
  obtain ⟨⟨i, a, c⟩, rfl⟩ := (A).surjective p
  change Measurable (warmTransportNamedRawRead ((rep i).relink a c))
  rw [warmTransportNamedRawRead_relink i a c]
  exact measurable_warmTransportNamedAssignmentRead i a c

local notation "P[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i

/-- The original measure contribution at a single named root, in the raw
physical section chosen from the closed probability law. -/
def warmTransportReservedNamedDeletion (q : ℝ) (home U : Set X)
    (a : B) (i : J[a]) (n : Name[a,i]) : Measure Rem :=
  ((P[q,a,i]).restrict ((st[a]).warmTransportClosedTerminalEvent (t[a,i]).frozen r home U n.val)).map
    (warmTransportNamedRawRead (N ⟨a, i, n⟩))

private def warmTransportNamedRawDeletion (q : ℝ) (home U : Set X) (p : Raw) : Measure Rem :=
  let s := p.stitch
  let t := p.tag
  ((s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors
    (s.canonicalFreezeFill t.root) q t.selection).restrict
      (s.warmTransportClosedTerminalEvent t.frozen r home U ⟨t.root, t.root_unfrozen⟩)).map
    (warmTransportNamedRawRead p)

private theorem warmTransportNamedRawDeletion_relink (q : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (i : Tag) (a : (rep i).Left) (c : (rep i).Right) :
    warmTransportNamedRawDeletion v r reg clearance cap visitors q home U ((rep i).relink a c) =
      (wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors (rep i) a c q home U).map
        (Sigma.mk i) := by
  let p := rep i
  let s := p.crossedStitch a c
  let t := p.crossedTag a c
  let e := selectedRecordCongr (p.rawFibre_stitch_eq a c) t
  let M := s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors
    (s.canonicalFreezeFill t.root) q t.selection
  let F := wholePeriodCanonicalSplitTerminalRecord p a c
  let S := s.warmTransportClosedTerminalEvent t.frozen r home U ⟨t.root, t.root_unfrozen⟩
  let S' := (p.relink a c).stitch.warmTransportClosedTerminalEvent (p.relink a c).tag.frozen r home U
    ⟨(p.relink a c).tag.root, (p.relink a c).tag.root_unfrozen⟩
  have hS' : MeasurableSet S' :=
    (p.relink a c).stitch.measurableSet_warmTransportClosedTerminalEvent _ r home U hHome hU _
  have hPre : e ⁻¹' S' = S := selectedRecordCongr_preimage_terminal (p.rawFibre_stitch_eq a c) t r home U
  let p' := p.relink a c
  have hMap : M.map e = p'.stitch.warmTransportPhysicalClosedRecordLaw p'.tag.frozen
      v r reg clearance cap visitors (p'.stitch.canonicalFreezeFill p'.tag.root) q p'.tag.selection :=
    map_selectedRecordCongr v r reg clearance cap visitors (p.rawFibre_stitch_eq a c) t q
  have hSelected : wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q = M := by
    rw [wholePeriodCanonicalTerminalSelectedRecord_eq_closed]
    unfold M OpenArmWholePeriodStitch.warmTransportPhysicalClosedRecordLaw
    congr 1
  unfold warmTransportNamedRawDeletion
  rw [warmTransportNamedRawRead_relink i a c]
  rw [wholePeriodCanonicalTerminalDeletionSummand,
    wholePeriodCanonicalTerminalDeletionSummand_event r p a c home U, hSelected]
  change ((p'.stitch.warmTransportPhysicalClosedRecordLaw p'.tag.frozen v r reg clearance cap visitors
    (p'.stitch.canonicalFreezeFill p'.tag.root) q p'.tag.selection).restrict S').map
      (warmTransportNamedAssignmentRead i a c) = _
  rw [← hMap]
  change ((M.map e).restrict S').map (warmTransportNamedAssignmentRead i a c) =
    ((M.restrict S).map (Prod.fst ∘ F)).map (Sigma.mk i)
  rw [Measure.restrict_map e.measurable hS', hPre]
  erw [Measure.map_map (measurable_warmTransportNamedAssignmentRead i a c) e.measurable,
    Measure.map_map (measurableEmbedding_deletionSigmaMk i).measurable (measurable_fst.comp F.measurable)]
  congr 1
  funext z
  change (⟨i, (F (e.symm (e z))).1⟩ : Rem) = ⟨i, (F z).1⟩
  rw [e.symm_apply_apply]

private theorem warmTransportNamedRawDeletion_named (q : ℝ) (home U : Set X)
    (a : B) (i : J[a]) (n : Name[a,i]) :
    warmTransportNamedRawDeletion v r reg clearance cap visitors q home U (N ⟨a, i, n⟩) =
      warmTransportReservedNamedDeletion v r reg clearance cap visitors q home U a i n := by
  let s := st[a]
  let t := t[a,i]
  have hP : s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors
      (s.canonicalFreezeFill n.val.val) q t.selection = P[q,a,i] := by
    unfold warmTransportReservedPhysicalBranch OpenArmWholePeriodStitch.warmTransportPhysicalClosedRecordLaw
    congr 1
  unfold warmTransportNamedRawDeletion warmTransportReservedNamedDeletion
  change ((s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors
      (s.canonicalFreezeFill n.val.val) q t.selection).restrict
    (s.warmTransportClosedTerminalEvent t.frozen r home U n.val)).map
      (warmTransportNamedRawRead (N ⟨a, i, n⟩)) = _
  rw [hP]

local notation "D[" q "," home "," U "," a "," i "," n "]" =>
  warmTransportReservedNamedDeletion v r reg clearance cap visitors q home U a i n
local notation "mark" => wholePeriodCanonicalMarkWeight b
local notation "K[" ρ "," U "]" =>
  (ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * wholePeriodCanonicalNormalization b v T

set_option maxHeartbeats 3800000 in
/-- The original terminal law is exactly the weighted sum over the
original free names in the actual reserved physical sections. -/
theorem warmTransportTerminalDeletionLaw_eq_reservedNamedSum (α q ρ : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q home U ρ =
      K[ρ,U] • ∑ a : B, mark α a.2.2 • ∑ i : J[a], ∑ n : Name[a,i], D[q,home,U,a,i,n] := by
  rw [warmTransportTerminalDeletionLaw_eq_smul_tagged b T k v r reg clearance cap visitors α q home U hHome hU ρ,
    wholePeriodCanonicalTerminalDeletion, smul_smul]
  congr 1
  let f (p : Raw) := mark α p.2.2.1 • warmTransportNamedRawDeletion v r reg clearance cap visitors q home U p
  have hAssigned :
      (∑ i : Tag, mark α (rep i).2.2.1 •
          (∑ a : (rep i).Left, ∑ c : (rep i).Right,
            wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors (rep i) a c q home U).map
              (Sigma.mk i)) = ∑ z, f (A z) := by
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr (by ext i; simp only [Finset.mem_univ]) fun i _ ↦ ?_
    have hI := (measurableEmbedding_deletionSigmaMk (E := WholePeriodCanonicalRemainderFibre b T k) i).measurable
    rw [← Measure.sum_fintype, Measure.map_sum hI.aemeasurable, Measure.sum_fintype, Finset.smul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Measure.sum_fintype, Measure.map_sum hI.aemeasurable, Measure.sum_fintype, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change mark α (rep i).2.2.1 • _ = mark α (rep i).2.2.1 •
      warmTransportNamedRawDeletion v r reg clearance cap visitors q home U ((rep i).relink a c)
    rw [warmTransportNamedRawDeletion_relink v r reg clearance cap visitors q hHome hU i a c]
  rw [hAssigned, (A).sum_comp f, ← (N).sum_comp f]
  simp only [Fintype.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  change mark α a.2.2 • warmTransportNamedRawDeletion v r reg clearance cap visitors q home U (N ⟨a, i, n⟩) = _
  rw [warmTransportNamedRawDeletion_named v r reg clearance cap visitors q home U a i n]

/-- The candidate distinguished by the original reserved physical section. -/
def warmTransportReservedNamedRoot (a : B) (i : J[a]) : Name[a,i] :=
  ⟨⟨(t[a,i]).root, (t[a,i]).root_unfrozen⟩, (t[a,i]).root_unselected⟩

local notation "n₀[" a "," i "]" => warmTransportReservedNamedRoot a i

/-- The contribution of the one reserved mark in each original physical
section, with the original terminal-law normalization. -/
def warmTransportGlobalReservedNamedDeletion (α q ρ : ℝ) (home U : Set X) : Measure Rem :=
  K[ρ,U] • ∑ a : B, mark α a.2.2 • ∑ i : J[a], D[q,home,U,a,i,n₀[a,i]]

/-- The contribution of all moving terminal names in the original
reserved physical sections. -/
def warmTransportGlobalMovingNamedDeletion (α q ρ : ℝ) (home U : Set X) : Measure Rem :=
  K[ρ,U] • ∑ a : B, mark α a.2.2 • ∑ i : J[a],
    ∑ n ∈ (Finset.univ : Finset Name[a,i]).erase n₀[a,i], D[q,home,U,a,i,n]

/-- The exact same output law is obtained at either endpoint by adding
the moving-name and one-reserved-name contributions. -/
theorem warmTransportTerminalDeletionLaw_eq_moving_add_reserved (α q ρ : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q home U ρ =
      warmTransportGlobalMovingNamedDeletion v r reg clearance cap visitors α q ρ home U +
      warmTransportGlobalReservedNamedDeletion v r reg clearance cap visitors α q ρ home U := by
  rw [warmTransportTerminalDeletionLaw_eq_reservedNamedSum v r reg clearance cap visitors α q ρ hHome hU]
  unfold warmTransportGlobalMovingNamedDeletion warmTransportGlobalReservedNamedDeletion
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ n₀[a,i])).symm

set_option maxHeartbeats 2500000 in
/-- Summing the reserved deletion over the original physical branches
costs at most one terminal mark under the closed probability law. -/
theorem warmTransportGlobalReservedNamedDeletion_univ_le {α : ℝ} (hα : 0 < α) (q ρ : ℝ)
    (home U : Set X)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    warmTransportGlobalReservedNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α q ρ home U univ ≤
      (ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * (ENNReal.ofReal α)⁻¹ := by
  let Z := wholePeriodCanonicalNormalization b v T
  let w (a : B) := Z * ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)
  let c := (ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹
  have hMass := sum_warmTransportReservedPhysicalBranch_lintegral_le b T k v r reg clearance cap visitors α q
    (g := fun _ ↦ 1) measurable_const
  have hProb' := (Measure.isProbabilityMeasure_map_iff
    (measurable_warmTransportReserveEnvironment b T k).aemeasurable).2 hProb
  rw [map_warmTransportReserveEnvironment] at hProb'
  simp only [lintegral_one, hProb'.measure_univ] at hMass
  have hMark (a : B) : Z * mark α a.2.2 = (ENNReal.ofReal α)⁻¹ * w a := by
    have h := ofReal_mul_wholePeriodCanonicalMarkWeight b hα a.2.2
    dsimp only [w]
    rw [← h, mul_left_comm Z, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα).ne'
      ENNReal.ofReal_ne_top, one_mul]
  have hEach (a : B) (i : J[a]) : D[q,home,U,a,i,n₀[a,i]] univ ≤ P[q,a,i] univ := by
    rw [warmTransportReservedNamedDeletion]
    erw [Measure.map_apply (measurable_warmTransportNamedRawRead _) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ _)
  unfold warmTransportGlobalReservedNamedDeletion
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  change (c * Z) * (∑ a : B, mark α a.2.2 * ∑ i : J[a], D[q,home,U,a,i,n₀[a,i]] univ) ≤ _
  rw [mul_assoc, Finset.mul_sum]
  simp_rw [← mul_assoc Z, hMark, mul_assoc, ← Finset.mul_sum]
  calc
    c * ((ENNReal.ofReal α)⁻¹ * ∑ a : B, w a * ∑ i : J[a], D[q,home,U,a,i,n₀[a,i]] univ) ≤
        c * ((ENNReal.ofReal α)⁻¹ * ∑ a : B, w a * ∑ i : J[a], P[q,a,i] univ) := by
      gcongr with a _ i _
      exact hEach a i
    _ ≤ c * ((ENNReal.ofReal α)⁻¹ * 1) := by
      gcongr
    _ = _ := by simp only [c, mul_one, mul_assoc]

end
end BoseEinstein
