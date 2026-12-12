import BoseEinstein.DeletionTransportSubperiodObservedBath
import BoseEinstein.OpenArmSubperiodCutoffLaw

/-! # Static tests follow from positive dynamic subperiod support -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

namespace OpenArmPhysicalFreezeLayout

variable {I B P V : Type*} {side : SideLength} (H : OpenArmPhysicalFreezeLayout I B P V side)

/-- The retained physical endpoint and bath gates depend on the arm
only through its original anchor tag and projected anchor. -/
theorem staticTests_of_pass_same_anchor (pieces : Finset P) (vertices : Finset V)
    (i : I) (s : Fin 2) (a b : OpenArmPhysicalArm B) (x : Torus side)
    (hTag : a.1 = b.1) (hAnchor : openArmPhysicalAnchor side a = openArmPhysicalAnchor side b)
    (hInitial : ¬ H.context.initialArmBad (a, x))
    (hLater : ¬ H.context.laterArmBad pieces vertices i s (a, x)) :
    ¬ H.context.endpointFar b x ∧
      (H.context.originalAnchors.filter (H.context.anchorNeighbor b)).card ≤ H.context.anchorCap ∧
      ¬ (∃ v ∈ H.context.originalAnchors, H.context.anchorTooClose b v) ∧
      ¬ H.context.laterArmBad pieces vertices i s (b, x) := by
  have hEnd : H.context.endpointFar a x ↔ H.context.endpointFar b x := by
    simp only [context, hAnchor]
  have hNear : H.context.anchorNeighbor a = H.context.anchorNeighbor b := by
    funext v
    simp only [context, hTag, hAnchor]
  have hClear : H.context.anchorTooClose a = H.context.anchorTooClose b := by
    funext v
    simp only [context, hTag, hAnchor]
  have hVisit : H.context.visits a = H.context.visits b := by
    funext p
    simp only [context, hAnchor]
  have hFrozen : H.context.frozenVertexTooClose i s (a, x) =
      H.context.frozenVertexTooClose i s (b, x) := by
    funext v
    simp only [context, hTag, hAnchor]
  refine ⟨fun h ↦ hInitial (Or.inr (Or.inr (Or.inl (hEnd.mpr h)))), ?_, ?_, ?_⟩
  · apply le_of_not_gt
    rw [← hNear]
    exact fun h ↦ hInitial (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rw [← hClear]
    exact fun h ↦ hInitial (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · simpa only [OpenArmFreezeContext.laterArmBad, hVisit, hFrozen] using hLater

end OpenArmPhysicalFreezeLayout

open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]
  (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
  (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩)

set_option maxHeartbeats 1100000 in
/-- A survivor draw at the physical anchor certifies the same static
gates for the direct lift, even when its winding is changed. -/
theorem subperiodRetainedStaticTests_of_allowedDraw (draw : CanonicalSubperiodLift b)
    (hTag : draw.1 = subperiodCanonicalAnchorTag τ σ j.val)
    (hAnchor : openArmPhysicalAnchor b.side draw = p.1 0)
    (hPass : draw ∈ (D.dynamicGeometry baseline).allowedArms
      Finset.univ F D.markPosition fill z j) :
    let a := localTorusPositionLift b.side (p.1 0)
    let x := deletionTerminalArmEnd b.side a (p.2 0)
    subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val) a x := by
  intro a x
  let E := D.markPosition z.1
  let record := splitArmRecord F E z.2 (fun _ ↦ fill)
  let S := D.sampledLayout
  let H := { S.layout with
    vertexPosition := S.vertex (z.1, record)
    piecePath := fun p s ↦ S.path (z.1, record) p (S.pieceClock p s) }
  let C := H.context
  let localDraw : CanonicalSubperiodLift b := (subperiodCanonicalAnchorTag τ σ j.val, a, x, 0)
  let m := E j.val.1 j.val.2
  let paths := frozenCollection C.exteriorPieces C.armPieces record F
  let vertices := frozenCollection C.exteriorVertices C.armVertices record F
  have hTests : ¬ C.initialArmBad (draw, m) ∧
      ¬ C.laterArmBad paths vertices j.val.1 j.val.2 (draw, m) :=
    hPass (Finset.mem_univ _)
  have hAnchor' : openArmPhysicalAnchor b.side draw = openArmPhysicalAnchor b.side localDraw :=
    hAnchor.trans (localTorusPositionProject_lift b.side _).symm
  exact H.staticTests_of_pass_same_anchor paths vertices j.val.1 j.val.2 draw localDraw m
    hTag hAnchor' hTests.1 hTests.2

/-- Positive mass of the actual tested pinned law supplies a survivor
draw with the observed anchor tag and projected anchor. -/
theorem subperiodRetainedStaticTests_of_positive_taggedPinnedAllowed (ht : 0 < D.duration)
    (hPin : p.1 0 = CanonicalSubperiodPair.observedAnchor D τ σ F z.1 j)
    (hSupport : 0 < (openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val)
      b.side ht p) ((D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j)) :
    let a := localTorusPositionLift b.side (p.1 0)
    let x := deletionTerminalArmEnd b.side a (p.2 0)
    subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val) a x := by
  intro a x
  let μ := openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side ht p
  let S := (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j
  have hFits := CanonicalSubperiodPair.fitsAnchor_taggedPinned_ae D τ σ F ht z.1 j p hPin
  by_contra hNone
  have hNull : ∀ᵐ draw ∂μ, draw ∉ S := by
    filter_upwards [hFits] with draw hFit hS
    exact hNone (subperiodRetainedStaticTests_of_allowedDraw D τ σ F baseline fill z j p draw
      hFit.1 (hFit.2.trans hPin.symm) hS)
  have hZero : μ S = 0 := by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hNull
  exact hSupport.ne' hZero

end
end BoseEinstein
