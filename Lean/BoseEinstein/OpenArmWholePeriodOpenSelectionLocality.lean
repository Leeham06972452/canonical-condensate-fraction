import BoseEinstein.OpenArmWholePeriodOpenPositiveLaw
import BoseEinstein.OpenArmSubperiodFreezeEndpointLocality
import BoseEinstein.OpenArmConditionalMarginals

/-! Independence of a whole-period selection coefficient from its free root pins. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private freezeAnchor_ne_rootExposed freezeMark_eq_rootExposed rootExposedVertex_injective
  exteriorStart_ne_rootExposed exteriorEnd_ne_rootExposed from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private readFreezePiece from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw
open private attachFreezeRecord insertOpenRootExterior openRootFreezeRecordInteraction
  from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private armStart armEnd exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests
open private openRootTestedArmWeight measurable_openRootTestedArmWeight openRootTrialArm
  from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion
open private weightedArmMass normalizeWeightedArm normalizeWeightedArm_eq_smul from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

noncomputable section

set_option maxHeartbeats 1000000

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (x y x' y' : Torus b.side)
variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exterior]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "U" => R → s.FreezeArm
local notation "lay" => s.physicalFreezeLayout r reg clearance cap visitors
local notation "sample" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "geom" => fun u ↦ s.openRootPhysicalFreezeGeometry t.root u r reg clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root
local notation "attach" => attachFreezeRecord s t.root

omit [Fintype s.Exterior] in
private theorem root_not_mem_physicalFreezeAnchorVertices :
    Sum.inr (s.rootExposedVertex t.root) ∉ s.physicalFreezeAnchorVertices := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
  exact freezeAnchor_ne_rootExposed s t.root a (Sum.inr.inj ha)

private theorem root_not_mem_physicalFreezeExteriorVertices :
    Sum.inr (s.rootExposedVertex t.root) ∉ s.physicalFreezeExteriorVertices := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
    exact exteriorStart_ne_rootExposed s t.root q (Sum.inr.inj hq)
  · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
    exact exteriorEnd_ne_rootExposed s t.root q (Sum.inr.inj hq)

omit [Fintype s.Exterior] in
private theorem root_not_mem_physicalFreezeArmVertices {i : s.Active} (hi : i ∈ F) (d : Fin 2) :
    Sum.inr (s.rootExposedVertex t.root) ∉ s.physicalFreezeArmVertices i d := by
  intro h
  simp only [physicalFreezeArmVertices, Finset.mem_insert, Finset.mem_image, Sum.inl_ne_inr, and_false,
    exists_false, or_false] at h
  rcases h with h | h
  · apply freezeAnchor_ne_rootExposed s t.root (s.freezeArmIndex (i, d))
    exact (Sum.inr.inj h).symm
  · apply t.root_unfrozen
    have h' : s.rootExposedVertex t.root = s.rootExposedVertex i :=
      (Sum.inr.inj h).trans (freezeMark_eq_rootExposed s (s.freezeArmIndex (i, d)))
    exact (rootExposedVertex_injective s h').symm ▸ hi

private theorem root_not_mem_frozenVertices (G : Finset s.Active) (hG : G ⊆ F) (d : s.PhysicalFreezeRecords) :
    Sum.inr (s.rootExposedVertex t.root) ∉ openArmFrozenVertexIds lay G d := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact s.root_not_mem_physicalFreezeExteriorVertices t h
  · obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨side, _, hs⟩ := Finset.mem_biUnion.mp h
    exact s.root_not_mem_physicalFreezeArmVertices t (hG hi) side hs

private def openRootRecordedSample (x y : Torus b.side) (fill : s.FreezeArm) (z : Z) : s.LiftedExterior × s.PhysicalFreezeRecords :=
  (insertOpenRootExterior s t.root x z.1, splitArmRecord F (ends x y z.1) z.2 (fun _ ↦ fill))

omit [Fintype s.Exterior] in
private theorem openRootRecordedSample_lift (z : Z) (i : s.Active) (d : Fin 2) :
    ((s.openRootRecordedSample t x y fill z).2 i d).1 = ((s.openRootRecordedSample t x' y' fill z).2 i d).1 := by
  by_cases hi : i ∈ F <;> simp [openRootRecordedSample, splitArmRecord, hi]

omit [Fintype s.Exterior] in
private theorem physicalFreezePath_openRootRecordedSample (z : Z) (p : s.PhysicalFreezePiece) :
    s.physicalFreezePath (s.openRootRecordedSample t x y fill z) p =
      s.physicalFreezePath (s.openRootRecordedSample t x' y' fill z) p := by
  rcases p with ⟨a, j⟩ | j
  · simp only [physicalFreezePath, s.openRootRecordedSample_lift t x y x' y' fill z]
  · rfl

omit [Fintype s.Exterior] in
private theorem physicalFreezeVertex_openRootRecordedSample (z : Z) (p : s.PhysicalFreezeVertex)
    (hp : p ≠ Sum.inr (s.rootExposedVertex t.root)) :
    s.physicalFreezeVertex (s.openRootRecordedSample t x y fill z) p =
      s.physicalFreezeVertex (s.openRootRecordedSample t x' y' fill z) p := by
  rcases p with ⟨a, j⟩ | j
  · simp only [physicalFreezeVertex, s.openRootRecordedSample_lift t x y x' y' fill z]
  · have hj : j ≠ s.rootExposedVertex t.root := fun h ↦ hp (congrArg Sum.inr h)
    exact (s.insertRootExposed_other t.root x z.1.1 ⟨j, hj⟩).trans
      (s.insertRootExposed_other t.root x' z.1.1 ⟨j, hj⟩).symm

private theorem openRootInitialArmBad_congr (z : Z) (q : s.FreezeArm × Torus b.side) :
    ((sample).context (s.openRootRecordedSample t x y fill z)).initialArmBad q ↔
      ((sample).context (s.openRootRecordedSample t x' y' fill z)).initialArmBad q := by
  apply (sample).initialArmBad_congr_visible q
  intro p hp
  exact s.physicalFreezeVertex_openRootRecordedSample t x y x' y' fill z p
    (fun h ↦ s.root_not_mem_physicalFreezeAnchorVertices t (h ▸ hp))

private theorem openRootLaterArmBad_congr (z : Z) (G : Finset s.Active) (hG : G ⊆ F)
    (i : s.Active) (d : Fin 2) (q : s.FreezeArm × Torus b.side) :
    let p := s.openRootRecordedSample t x y fill z
    let p' := s.openRootRecordedSample t x' y' fill z
    ((sample).context p).laterArmBad (openArmFrozenPieceIds lay G p.2)
        (openArmFrozenVertexIds lay G p.2) i d q ↔
      ((sample).context p').laterArmBad (openArmFrozenPieceIds lay G p'.2)
        (openArmFrozenVertexIds lay G p'.2) i d q := by
  intro p p'
  change ((sample).context p).laterArmBad (openArmFrozenPieceIds lay G p.2)
      (openArmFrozenVertexIds lay G p.2) i d q ↔
    ((sample).context p').laterArmBad (openArmFrozenPieceIds lay G p.2) (openArmFrozenVertexIds lay G p.2) i d q
  apply (sample).laterArmBad_congr_visible _ _ i d q
  · intro a _
    exact s.physicalFreezePath_openRootRecordedSample t x y x' y' fill z a
  · intro a ha
    exact s.physicalFreezeVertex_openRootRecordedSample t x y x' y' fill z a
      (fun h ↦ s.root_not_mem_frozenVertices t r reg clearance cap visitors G hG p.2 (h ▸ ha))

/-- The exact allowed test for a surviving arm depends on its own
endpoint and the frozen trajectories. Other root endpoints can move. -/
theorem openRootAllowedArms_congr (z : Z) (j : R)
    (hPin : ends x y z.1 j.val.1 j.val.2 = ends x' y' z.1 j.val.1 j.val.2) :
    (geom x).allowedArms Finset.univ F (ends x y) fill z j =
      (geom x').allowedArms Finset.univ F (ends x' y') fill z j := by
  ext a
  let q := (a, ends x y z.1 j.val.1 j.val.2)
  let p := s.openRootRecordedSample t x y fill z
  let p' := s.openRootRecordedSample t x' y' fill z
  change (j.val.1 ∈ Finset.univ → ((sample).context p).ArmPass F p.2 j.val.1 j.val.2 q) ↔
    (j.val.1 ∈ Finset.univ → ((sample).context p').ArmPass F p'.2 j.val.1 j.val.2 (a, ends x' y' z.1 j.val.1 j.val.2))
  rw [← hPin]
  apply imp_congr_right
  intro _
  exact and_congr (not_congr (s.openRootInitialArmBad_congr t x y x' y' r reg clearance cap visitors fill z q))
    (not_congr (s.openRootLaterArmBad_congr t x y x' y' r reg clearance cap visitors fill z F (fun _ h ↦ h) _ _ q))

omit [Fintype s.Exterior] in
theorem openRootPhysicalFreezeEnds_congr_nonroot (z : Z) (i : s.Active) (hi : i ≠ t.root) (d : Fin 2) :
    ends x y z.1 i d = ends x' y' z.1 i d := by
  simp only [openRootPhysicalFreezeEnds, ite_eq_right hi, physicalFreezeEnds, freezeMarkPosition, projectLiftedExterior,
    insertOpenRootExterior, splitRootLiftedExterior_symm_apply, s.freezePins_insertRootExposed]
  have h : (s.freezeArmIndex (i, d)).1 ≠ t.root := hi
  simp only [dite_eq_right h]

variable (v : Interaction)

omit [Fintype s.Exterior] in
private theorem freezeHalfFactor_attachFreezeRecord_congr (z : Z) (c : Bool)
    (j : Unit ⊕ (R ⊕ Sym2 R)) (u : U) :
    s.freezeHalfFactor F c v j (dropExteriorLifts s F (attach x F z)) u =
      s.freezeHalfFactor F c v j (dropExteriorLifts s F (attach x' F z)) u := by
  let p := dropExteriorLifts s F (attach x F z)
  let p' := dropExteriorLifts s F (attach x' F z)
  let H := s.physicalFreezeHalfPieces F c
  have hRead (i : Fin b.particles) (slot : Unit) (a : Unit ⊕ s.FreezeArm) : H.read i slot (p, a) = H.read i slot (p', a) := by
    change readFreezePiece s F (s.edgeIndex.symm (c, i)) (p, a) = readFreezePiece s F (s.edgeIndex.symm (c, i)) (p', a)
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

omit [Fintype s.Exterior] in
theorem openRootFreezeUnaryDensity_congr (z : Z) (j : R) (a : s.FreezeArm) :
    s.openRootFreezeUnaryDensity t.root v x F j (z, a) = s.openRootFreezeUnaryDensity t.root v x' F j (z, a) := by
  unfold openRootFreezeUnaryDensity physicalFreezeUnaryDensity freezeIndividualDensity
  rw [s.freezeHalfFactor_attachFreezeRecord_congr t x x' v z true,
    s.freezeHalfFactor_attachFreezeRecord_congr t x x' v z false]

omit [Fintype s.Exterior] in
theorem openRootFreezeRecordInteraction_congr (z : Z) :
    openRootFreezeRecordInteraction s t.root x v F fill z = openRootFreezeRecordInteraction s t.root x' v F fill z := by
  unfold openRootFreezeRecordInteraction
  dsimp only
  rw [s.freezeHalfFactor_attachFreezeRecord_congr t x x' v z true,
    s.freezeHalfFactor_attachFreezeRecord_congr t x x' v z false]

omit [Fintype s.Exterior] in
theorem openRootFreezeArmKernel_congr (z : Z) (j : R)
    (hPin : ends x y z.1 j.val.1 j.val.2 = ends x' y' z.1 j.val.1 j.val.2) :
    s.openRootFreezeArmKernel t.root x y j.val z.1 = s.openRootFreezeArmKernel t.root x' y' j.val z.1 := by
  let d := j.val.2
  let z₁ := if (s.freezeArmIndex j.val).2 then y else x
  let z₂ := if (s.freezeArmIndex j.val).2 then y' else x'
  change s.liftedFreezeArmKernel j.val ((s.splitRootLiftedExterior t.root).symm (z.1, z₁)) =
    s.liftedFreezeArmKernel j.val ((s.splitRootLiftedExterior t.root).symm (z.1, z₂))
  by_cases h : j.val.1 = t.root
  · have h' : (if d = 0 then y else x) = if d = 0 then y' else x' := by
      simpa only [openRootPhysicalFreezeEnds, h, ite_true, d] using hPin
    have hb : (s.freezeArmIndex j.val).2 = true ↔ d = 0 := by
      change (!(finTwoEquiv d)) = true ↔ d = 0
      exact (show ∀ i : Fin 2, (!(finTwoEquiv i)) = true ↔ i = 0 by decide) d
    have he : z₁ = z₂ := by simpa only [z₁, z₂, hb] using h'
    rw [he]
  · simp only [splitRootLiftedExterior_symm_apply]
    exact s.liftedFreezeArmKernel_insertRootExposed t.root z₁ z₂ z.1.1 z.1.2 j.val h

local notation "tested" => fun a c ↦ s.openRootTestedArmKernel t.root v a c r reg clearance cap visitors F fill
local notation "normArm" => fun a c ↦ s.openRootNormalizedArmKernel t.root v a c r reg clearance cap visitors F fill
local notation "normalized" => fun a c ↦ s.openRootNormalizedProductKernel t.root v a c r reg clearance cap visitors F fill

theorem openRootTestedArmKernel_congr (z : Z) (j : R)
    (hPin : ends x y z.1 j.val.1 j.val.2 = ends x' y' z.1 j.val.1 j.val.2) :
    (tested x y) j z = (tested x' y') j z := by
  rw [s.openRootTestedArmKernel_apply, s.openRootTestedArmKernel_apply,
    s.openRootFreezeArmKernel_congr t x y x' y' z j hPin,
    s.openRootAllowedArms_congr t x y x' y' r reg clearance cap visitors fill z j hPin]
  exact congrArg (fun f ↦ _root_.MeasureTheory.Measure.withDensity _ f)
    (funext (s.openRootFreezeUnaryDensity_congr t x x' v z j))

private theorem openRootNormalizedArmKernel_apply (z : Z) (j : R) :
    (normArm x y) j z = if (tested x y) j z univ = 0 then s.openRootFreezeArmKernel t.root x y j.val z.1
      else ((tested x y) j z univ)⁻¹ • (tested x y) j z := by
  let K := openRootTrialArm s t.root x y F j
  let w := openRootTestedArmWeight s t.root v x y r reg clearance cap visitors F fill j
  have hw : Measurable w := measurable_openRootTestedArmWeight s t.root v x y r reg clearance cap visitors F fill j
  have hTest : (tested x y) j z = (K z).withDensity (fun a ↦ w (z, a)) := by
    unfold openRootTestedArmKernel
    exact Kernel.withDensity_apply _ (by simpa only [Function.uncurry_curry] using hw) _
  have hMass : (tested x y) j z univ = weightedArmMass K w z := by
    rw [hTest, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  change normalizeWeightedArm K hw z = _
  by_cases hz : weightedArmMass K w z = 0
  · have hz' : z ∉ {p | ∫⁻ a, w (p, a) ∂K p = 0}ᶜ := not_not_intro hz
    rw [normalizeWeightedArm, Kernel.piecewise_apply, ite_eq_right hz', hMass, ite_eq_left hz]
    rfl
  · rw [normalizeWeightedArm_eq_smul K hw z hz, hMass, ite_eq_right hz, hTest]

theorem openRootNormalizedArmKernel_congr (z : Z) (j : R)
    (hPin : ends x y z.1 j.val.1 j.val.2 = ends x' y' z.1 j.val.1 j.val.2) :
    (normArm x y) j z = (normArm x' y') j z := by
  simp only [s.openRootNormalizedArmKernel_apply,
    s.openRootTestedArmKernel_congr t x y x' y' r reg clearance cap visitors fill v z j hPin,
    s.openRootFreezeArmKernel_congr t x y x' y' z j hPin]

theorem map_eval_openRootNormalizedProductKernel (z : Z) (j : R) :
    ((normalized x y) z).map (fun (a : U) ↦ a j) = (normArm x y) j z := by
  let m := fun i : R ↦ (normArm x y) i z
  change (Measure.pi m).map (fun (a : U) ↦ a j) = m j
  rw [Measure.pi_map_eval]
  simp [m]

/-- The actual coefficient computed from selected tested lifts cannot
see either of the two root pins when the root is free. -/
theorem openRootSelectionWeight_congr_freeRoot (z : Z) (q : ℝ) :
    s.openRootSelectionWeight t.root v x y r reg clearance cap visitors F fill z q t.selection =
      s.openRootSelectionWeight t.root v x' y' r reg clearance cap visitors F fill z q t.selection := by
  have hEdges : s.openRootObservedCutoff t.root x r cap F z = s.openRootObservedCutoff t.root x' r cap F z :=
    s.freezeCutoffEdges_insertRootExposed F t.root r cap x x' z.1.1
  unfold openRootSelectionWeight
  rw [← hEdges]
  congr 1
  apply openArmInteractionExpansion_eq_of_selected_marginals (A := fun _ : R ↦ s.FreezeArm)
    Sym2.toFinset _ (s.freezeMutualDeficit F v) (s.measurable_freezeMutualDeficit F v)
    (fun i (a : U) ↦ a i) (fun i (a : U) ↦ a i) (fun i ↦ measurable_pi_apply i) (fun i ↦ measurable_pi_apply i)
    (s.iIndepFun_openRootNormalizedProductKernel t.root v x y r reg clearance cap visitors F fill z)
    (s.iIndepFun_openRootNormalizedProductKernel t.root v x' y' r reg clearance cap visitors F fill z)
  intro j hj
  have hNe : j.val.1 ≠ t.root := by
    intro h
    have heq : j = ⟨(t.root, j.val.2), t.root_unfrozen⟩ := Subtype.ext (Prod.ext h rfl)
    rw [heq, t.root_unselected] at hj
    contradiction
  rw [s.map_eval_openRootNormalizedProductKernel, s.map_eval_openRootNormalizedProductKernel]
  exact s.openRootNormalizedArmKernel_congr t x y x' y' r reg clearance cap visitors fill v z j
    (s.openRootPhysicalFreezeEnds_congr_nonroot t x y x' y' z _ hNe _)

end
end BoseEinstein.OpenArmWholePeriodStitch
