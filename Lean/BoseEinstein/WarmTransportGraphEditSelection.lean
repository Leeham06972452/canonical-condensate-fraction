import BoseEinstein.WarmTransportGraphEditRemainder

/-! A seam edit at free marks preserves the measured positive selection coefficient. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private freezeAnchor_ne_rootExposed freezeMark_eq_rootExposed rootExposedVertex_injective
  exteriorStart_ne_rootExposed exteriorEnd_ne_rootExposed from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private armStart armEnd exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private openRootRecordedSample openRootNormalizedArmKernel_apply from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private readFreezePiece from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw
open private attachFreezeRecord openRootFreezeRecordInteraction from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

set_option maxHeartbeats 1400000

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (x : G → Torus b.side)

local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "Z" => s.OpenRootFreezeRecord t.root F

variable (hRoot : t.root ∉ G) (ξ ζ : Torus b.side)

local notation "edit" => s.warmTransportEditRemainder t G x
local notation "ends" => s.openRootPhysicalFreezeEnds t.root ξ ζ

omit hRoot in
private theorem recordedArm_warmSeamEditRecord (fill : s.FreezeArm) (z : Z) (i : s.Active) (d : Fin 2) :
    ((openRootRecordedSample s t ξ ζ fill (edit z)).2 i d).1 =
      ((openRootRecordedSample s t ξ ζ fill z).2 i d).1 := by
  by_cases hi : i ∈ F <;> simp [openRootRecordedSample, splitArmRecord, hi, warmTransportEditRemainder]

omit hRoot in
private theorem recordedPath_warmSeamEditRecord (fill : s.FreezeArm) (z : Z) (p : s.PhysicalFreezePiece) :
    s.physicalFreezePath (openRootRecordedSample s t ξ ζ fill (edit z)) p =
      s.physicalFreezePath (openRootRecordedSample s t ξ ζ fill z) p := by
  rcases p with ⟨a, j⟩ | j
  · simp only [physicalFreezePath, s.recordedArm_warmSeamEditRecord t G x ξ ζ fill z]
  · rfl

include hRoot in
private theorem recordedVertex_warmSeamEditRecord (fill : s.FreezeArm) (z : Z) (p : s.PhysicalFreezeVertex)
    (hp : ∀ i : G, Sum.inr (s.rootExposedVertex i.val) ≠ p) :
    s.physicalFreezeVertex (openRootRecordedSample s t ξ ζ fill (edit z)) p =
      s.physicalFreezeVertex (openRootRecordedSample s t ξ ζ fill z) p := by
  rcases p with ⟨a, j⟩ | j
  · simp only [physicalFreezeVertex, s.recordedArm_warmSeamEditRecord t G x ξ ζ fill z]
  · change ((s.splitRootExposed t.root).symm (ξ, (edit z).1.1)) j =
      ((s.splitRootExposed t.root).symm (ξ, z.1.1)) j
    rw [s.insertRootExposed_warmTransportEditRemainder t G x hRoot]
    exact s.warmSeamEditExposed_off_marks G x _ j (fun i h ↦ hp i (congrArg Sum.inr h))

variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm) [Fintype s.Exterior]

local notation "lay" => s.physicalFreezeLayout r reg clearance cap visitors
local notation "sample" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "recorded" => fun z ↦ openRootRecordedSample s t ξ ζ fill z

omit [Fintype s.Exterior] in
private theorem seam_not_in_layoutAnchors (i : G) :
    Sum.inr (s.rootExposedVertex i.val) ∉ s.physicalFreezeAnchorVertices := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
  exact freezeAnchor_ne_rootExposed s i.val a (Sum.inr.inj ha)

private theorem seam_not_in_layoutFrozen (i : G) (H : Finset s.Active) (hH : i.val ∉ H)
    (z : s.PhysicalFreezeRecords) :
    Sum.inr (s.rootExposedVertex i.val) ∉ openArmFrozenVertexIds lay H z := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
      exact exteriorStart_ne_rootExposed s i.val q (Sum.inr.inj hq)
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
      exact exteriorEnd_ne_rootExposed s i.val q (Sum.inr.inj hq)
  · obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hj'
    change Sum.inr (s.rootExposedVertex i.val) ∈ s.physicalFreezeArmVertices j d at hd
    simp only [physicalFreezeArmVertices, Finset.mem_insert, Finset.mem_image, Sum.inl_ne_inr, and_false,
      exists_false, or_false] at hd
    rcases hd with hd | hd
    · exact freezeAnchor_ne_rootExposed s i.val (s.freezeArmIndex (j, d)) (Sum.inr.inj hd).symm
    · have he : s.rootExposedVertex i.val = s.rootExposedVertex j :=
        (Sum.inr.inj hd).trans (freezeMark_eq_rootExposed s (s.freezeArmIndex (j, d)))
      exact hH ((rootExposedVertex_injective s he).symm ▸ hj)

include hRoot in
private theorem warmSeam_initialArmBad_iff (z : Z) (q : s.FreezeArm × Torus b.side) :
    ((sample).context (recorded (edit z))).initialArmBad q ↔
      ((sample).context (recorded z)).initialArmBad q := by
  apply (sample).initialArmBad_congr_visible q
  intro p hp
  exact s.recordedVertex_warmSeamEditRecord t G x hRoot ξ ζ fill z p
    (fun i h ↦ s.seam_not_in_layoutAnchors G i (h ▸ hp))

include hRoot in
private theorem warmSeam_laterArmBad_iff (z : Z) (H : Finset s.Active) (hH : Disjoint G H)
    (i : s.Active) (d : Fin 2) (q : s.FreezeArm × Torus b.side) :
    let p := recorded (edit z)
    let p' := recorded z
    ((sample).context p).laterArmBad (openArmFrozenPieceIds lay H p.2)
        (openArmFrozenVertexIds lay H p.2) i d q ↔
      ((sample).context p').laterArmBad (openArmFrozenPieceIds lay H p'.2)
        (openArmFrozenVertexIds lay H p'.2) i d q := by
  intro p p'
  have hPiece : openArmFrozenPieceIds lay H p.2 = openArmFrozenPieceIds lay H p'.2 := by
    unfold openArmFrozenPieceIds
    apply congrArg (_ ∪ ·)
    apply congrArg (H.biUnion)
    funext j
    apply congrArg (Finset.univ.biUnion)
    funext d
    rw [show (p.2 j d).1 = (p'.2 j d).1 from s.recordedArm_warmSeamEditRecord t G x ξ ζ fill z j d]
  have hVertex : openArmFrozenVertexIds lay H p.2 = openArmFrozenVertexIds lay H p'.2 := by
    unfold openArmFrozenVertexIds
    apply congrArg (_ ∪ ·)
    apply congrArg (H.biUnion)
    funext j
    apply congrArg (Finset.univ.biUnion)
    funext d
    rw [show (p.2 j d).1 = (p'.2 j d).1 from s.recordedArm_warmSeamEditRecord t G x ξ ζ fill z j d]
  rw [hPiece, hVertex]
  apply (sample).laterArmBad_congr_visible _ _ i d q
  · intro a _
    exact s.recordedPath_warmSeamEditRecord t G x ξ ζ fill z a
  · intro a ha
    exact s.recordedVertex_warmSeamEditRecord t G x hRoot ξ ζ fill z a (fun j h ↦
      s.seam_not_in_layoutFrozen G r reg clearance cap visitors j H
        (fun hJ ↦ Finset.disjoint_left.mp hH j.property hJ) p'.2 (h ▸ ha))

local notation "geom" => s.openRootPhysicalFreezeGeometry t.root ξ r reg clearance cap visitors fill

include hRoot in
theorem openRootAllowedArms_warmSeamEditRecord (hFrozen : Disjoint G F) (z : Z)
    (j : R) (hj : j.val.1 ∉ G) :
    (geom).allowedArms Finset.univ F ends fill (edit z) j = (geom).allowedArms Finset.univ F ends fill z j := by
  ext a
  let q := (a, ends z.1 j.val.1 j.val.2)
  let p := recorded (edit z)
  let p' := recorded z
  change (j.val.1 ∈ Finset.univ → ((sample).context p).ArmPass F p.2 j.val.1 j.val.2
      (a, ends (edit z).1 j.val.1 j.val.2)) ↔
    (j.val.1 ∈ Finset.univ → ((sample).context p').ArmPass F p'.2 j.val.1 j.val.2 q)
  rw [s.openRootPhysicalFreezeEnds_warmTransportEditRemainder_of_notMem t G x hRoot ξ ζ z _ hj]
  apply imp_congr_right
  intro _
  exact and_congr (not_congr (s.warmSeam_initialArmBad_iff t G x hRoot ξ ζ r reg clearance cap visitors fill z q))
    (not_congr (s.warmSeam_laterArmBad_iff t G x hRoot ξ ζ r reg clearance cap visitors fill z F hFrozen _ _ q))

omit [Fintype s.Exterior] in
include hRoot in
theorem openRootFreezeArmKernel_warmSeamEditRecord_of_notMem (z : Z) (j : R) (hj : j.val.1 ∉ G) :
    s.openRootFreezeArmKernel t.root ξ ζ j.val (edit z).1 =
      s.openRootFreezeArmKernel t.root ξ ζ j.val z.1 := by
  let a := s.freezeArmIndex j.val
  let w := if a.2 then ζ else ξ
  change s.freezeArmKernel j.val ((s.splitRootExposed t.root).symm (w, (edit z).1.1), fun _ ↦ 0) =
    s.freezeArmKernel j.val ((s.splitRootExposed t.root).symm (w, z.1.1), fun _ ↦ 0)
  rw [s.insertRootExposed_warmTransportEditRemainder t G x hRoot]
  have h : (s.freezeArmIndex j.val).1 ∉ G := hj
  simp only [freezeArmKernel, Kernel.comap_apply]
  exact congrArg _ (s.freezePins_warmSeamEditExposed_of_notMem G x
    ((s.splitRootExposed t.root).symm (w, z.1.1)) (s.freezeArmIndex j.val) h)

variable (v : Interaction)

omit hRoot [Fintype s.Exterior] in
private theorem freezeHalfFactor_warmSeamEditRecord (z : Z) (c : Bool)
    (j : Unit ⊕ (R ⊕ Sym2 R)) (u : R → s.FreezeArm) :
    s.freezeHalfFactor F c v j (dropExteriorLifts s F (attachFreezeRecord s t.root ξ F (edit z))) u =
      s.freezeHalfFactor F c v j (dropExteriorLifts s F (attachFreezeRecord s t.root ξ F z)) u := by
  let p := dropExteriorLifts s F (attachFreezeRecord s t.root ξ F (edit z))
  let p' := dropExteriorLifts s F (attachFreezeRecord s t.root ξ F z)
  let H := s.physicalFreezeHalfPieces F c
  have hRead (i : Fin b.particles) (slot : Unit) (a : Unit ⊕ s.FreezeArm) : H.read i slot (p, a) = H.read i slot (p', a) := by
    change readFreezePiece s F (s.edgeIndex.symm (c, i)) (p, a) =
      readFreezePiece s F (s.edgeIndex.symm (c, i)) (p', a)
    cases h : s.edgeIndex.symm (c, i) <;> rfl
  change H.factor subperiodArmInterval v s.halfTime.val j p u = H.factor subperiodArmInterval v s.halfTime.val j p' u
  have hPath (i : Fin b.particles) (slot : Unit) : H.path i slot p u = H.path i slot p' u := by
    unfold PhysicalPieces.path
    exact hRead i slot _
  unfold PhysicalPieces.factor
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs
  · simp only [PhysicalPieces.comparison, hPath]
  · rfl

omit hRoot [Fintype s.Exterior] in
theorem openRootFreezeUnaryDensity_warmSeamEditRecord (z : Z) (j : R) (a : s.FreezeArm) :
    s.openRootFreezeUnaryDensity t.root v ξ F j (edit z, a) =
      s.openRootFreezeUnaryDensity t.root v ξ F j (z, a) := by
  unfold openRootFreezeUnaryDensity physicalFreezeUnaryDensity freezeIndividualDensity
  rw [s.freezeHalfFactor_warmSeamEditRecord t G x ξ v z true, s.freezeHalfFactor_warmSeamEditRecord t G x ξ v z false]

omit hRoot [Fintype s.Exterior] in
theorem openRootFreezeRecordInteraction_warmSeamEditRecord (z : Z) :
    openRootFreezeRecordInteraction s t.root ξ v F fill (edit z) =
      openRootFreezeRecordInteraction s t.root ξ v F fill z := by
  unfold openRootFreezeRecordInteraction
  dsimp only
  rw [s.freezeHalfFactor_warmSeamEditRecord t G x ξ v z true, s.freezeHalfFactor_warmSeamEditRecord t G x ξ v z false]

local notation "tested" => s.openRootTestedArmKernel t.root v ξ ζ r reg clearance cap visitors F fill
local notation "normArm" => s.openRootNormalizedArmKernel t.root v ξ ζ r reg clearance cap visitors F fill
local notation "normalized" => s.openRootNormalizedProductKernel t.root v ξ ζ r reg clearance cap visitors F fill

include hRoot in
/-- Unchanged arms have identical physical tests and individual
interaction factors after editing other unfrozen marks. -/
theorem openRootTestedArmKernel_warmSeamEditRecord (hFrozen : Disjoint G F)
    (z : Z) (j : R) (hj : j.val.1 ∉ G) :
    tested j (edit z) = tested j z := by
  rw [s.openRootTestedArmKernel_apply, s.openRootTestedArmKernel_apply,
    s.openRootFreezeArmKernel_warmSeamEditRecord_of_notMem t G x hRoot ξ ζ z j hj,
    s.openRootAllowedArms_warmSeamEditRecord t G x hRoot ξ ζ r reg clearance cap visitors fill hFrozen z j hj]
  exact congrArg (fun f ↦ _root_.MeasureTheory.Measure.withDensity _ f)
    (funext (s.openRootFreezeUnaryDensity_warmSeamEditRecord t G x ξ v z j))

include hRoot in
theorem openRootNormalizedArmKernel_warmSeamEditRecord (hFrozen : Disjoint G F)
    (z : Z) (j : R) (hj : j.val.1 ∉ G) :
    normArm j (edit z) = normArm j z := by
  simp only [openRootNormalizedArmKernel_apply,
    s.openRootTestedArmKernel_warmSeamEditRecord t G x hRoot ξ ζ r reg clearance cap visitors fill v hFrozen z j hj,
    s.openRootFreezeArmKernel_warmSeamEditRecord_of_notMem t G x hRoot ξ ζ z j hj]

set_option maxHeartbeats 1500000 in
include hRoot in
/-- The actual Bernoulli expansion coefficient does not see edited marks
outside the frozen and selected arms. -/
theorem openRootSelectionWeight_warmSeamEditRecord (hFrozen : Disjoint G F)
    (hSelected : ∀ j : R, t.selection j = true → j.val.1 ∉ G) (z : Z) (q : ℝ) :
    s.openRootSelectionWeight t.root v ξ ζ r reg clearance cap visitors F fill (edit z) q t.selection =
      s.openRootSelectionWeight t.root v ξ ζ r reg clearance cap visitors F fill z q t.selection := by
  unfold openRootSelectionWeight
  rw [s.openRootObservedCutoff_warmTransportEditRemainder t G x hRoot r cap ξ z]
  congr 1
  apply openArmInteractionExpansion_eq_of_selected_marginals (A := fun _ : R ↦ s.FreezeArm)
    Sym2.toFinset _ (s.freezeMutualDeficit F v) (s.measurable_freezeMutualDeficit F v)
    (fun i (a : R → s.FreezeArm) ↦ a i) (fun i (a : R → s.FreezeArm) ↦ a i)
    (fun i ↦ measurable_pi_apply i) (fun i ↦ measurable_pi_apply i)
    (s.iIndepFun_openRootNormalizedProductKernel t.root v ξ ζ r reg clearance cap visitors F fill (edit z))
    (s.iIndepFun_openRootNormalizedProductKernel t.root v ξ ζ r reg clearance cap visitors F fill z)
  intro j hj
  rw [s.map_eval_openRootNormalizedProductKernel, s.map_eval_openRootNormalizedProductKernel]
  exact s.openRootNormalizedArmKernel_warmSeamEditRecord t G x hRoot ξ ζ r reg clearance cap visitors fill v
    hFrozen z j (hSelected j hj)

end
end BoseEinstein.OpenArmWholePeriodStitch
