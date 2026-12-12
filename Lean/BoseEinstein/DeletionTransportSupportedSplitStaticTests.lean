import BoseEinstein.DeletionTransportSupportedSplitPinSeparation
import BoseEinstein.DeletionTransportSubperiodRetainedTests

/-! # Static arm tests on the nonzero split base -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

noncomputable section

open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests
open private subperiodSplitTestedArm_faces_observed from BoseEinstein.DeletionTransportSupportedSplitPinSeparation

set_option maxHeartbeats 1100000 in
/-- The static part of a survivor test can be read at any Euclidean lift
of the same observed anchor and the same tag. It does not depend on the
noise or lifted terminal endpoint of the witness. -/
theorem subperiodRetainedStaticTests_of_allowed {b : Box} {Ω : Type*} [MeasurableSpace Ω]
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : CanonicalSubperiodLift b)
    (hAllowed : p ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j)
    (tag : Fin b.particles × Fin 2) (a x : Point)
    (hTag : p.1 = tag) (hAnchor : openArmPhysicalAnchor b.side p = deletionTerminalArmAnchor b.side a) :
    subperiodRetainedStaticTests D F baseline fill z j tag a x := by
  classical
  let C := (D.dynamicGeometry baseline).recordedContext z.1 F (D.markPosition z.1) fill z.2
  let m := D.markPosition z.1 j.val.1 j.val.2
  let q : CanonicalSubperiodLift b := (tag, a, x, 0)
  have hTag' : p.1 = q.1 := hTag
  have hAnchor' : openArmPhysicalAnchor b.side p = openArmPhysicalAnchor b.side q := hAnchor
  have hEnd : C.endpointFar p m = C.endpointFar q m := by
    change (6 * D.r < torusDistance b.side (openArmPhysicalAnchor b.side p) m) = _
    rw [hAnchor']
    rfl
  have hNeighbor : C.anchorNeighbor p = C.anchorNeighbor q := by
    funext i
    change ((D.layout.vertexPhase (.inl p.1) = D.layout.vertexPhase i) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side p) ((D.sampledLayout).vertex _ i) ≤ 50 * D.r) = _
    rw [hTag', hAnchor']
    rfl
  have hClose : C.anchorTooClose p = C.anchorTooClose q := by
    funext i
    change (((.inl p.1 : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)) ≠ i ∧
      D.layout.vertexPhase (.inl p.1) = D.layout.vertexPhase i) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side p) ((D.sampledLayout).vertex _ i) ≤ D.clearance) = _
    rw [hTag', hAnchor']
    rfl
  have hVisit : C.visits p = C.visits q := by
    funext i
    change (∃ t ∈ Icc (0 : ℝ) D.duration,
      torusDistance b.side (openArmPhysicalAnchor b.side p) (localTorusPositionProject b.side _) < 12 * D.r) = _
    rw [hAnchor']
    rfl
  have hFrozenClose : C.frozenVertexTooClose j.val.1 j.val.2 (p, m) =
      C.frozenVertexTooClose j.val.1 j.val.2 (q, m) := by
    funext i
    change ((((.inl p.1 : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)) ≠ i ∧
      D.layout.vertexPhase (.inl p.1) = D.layout.vertexPhase i) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side p) ((D.sampledLayout).vertex _ i) ≤ D.clearance) ∨ _) = _
    rw [hTag', hAnchor']
    rfl
  obtain ⟨hInitial, hLater⟩ := hAllowed (Finset.mem_univ _)
  unfold subperiodRetainedStaticTests
  change ¬ C.endpointFar q m ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hEnd]
    exact fun h ↦ hInitial (Or.inr (Or.inr (Or.inl h)))
  · change (C.originalAnchors.filter (C.anchorNeighbor q)).card ≤ C.anchorCap
    rw [← hNeighbor]
    exact Nat.le_of_not_gt (fun h ↦ hInitial (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · change ¬ (∃ i ∈ C.originalAnchors, C.anchorTooClose q i)
    rw [← hClose]
    exact fun h ↦ hInitial (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · let r := splitArmRecord F (D.markPosition z.1) z.2 (fun _ ↦ fill)
    let paths := frozenCollection C.exteriorPieces C.armPieces r F
    let vertices := frozenCollection C.exteriorVertices C.armVertices r F
    change ¬ C.laterArmBad paths vertices j.val.1 j.val.2 (q, m)
    change ¬ C.laterArmBad paths vertices j.val.1 j.val.2 (p, m) at hLater
    unfold OpenArmFreezeContext.laterArmBad at hLater ⊢
    rw [← hVisit, ← hFrozenClose]
    exact hLater

set_option maxHeartbeats 1100000 in
/-- Nonzero physical split base supplies the static retained-chart
tests at the actual canonical Euclidean lift of every measured arm pin. -/
theorem subperiodSplitPositiveBranchBase_staticTests
    (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : SubperiodSplitArm b) (hRoot : root ∉ F) (x y : Torus b.side) (z : SubperiodSplitFrozenArray b root F)
    (hBase : subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot x y z ≠ 0) (j : RemainingArm F) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let pin := subperiodSplitArmPins b root τ σ x y j.val z.1
    let a := localTorusPositionLift b.side (pin.1 0)
    subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val)
      a (deletionTerminalArmEnd b.side a (pin.2 0)) := by
  intro D pin a
  have hMass := (subperiodSplitPositiveBranchBase_nonzero_valid_arms b root v l hr τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill hRoot x y z hBase).2 j
  obtain ⟨p, hFit, hAllowed⟩ := subperiodSplitTestedArm_faces_observed b root v hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill x y z j hMass
  have hPin : pin.1 0 = observedAnchor D τ σ F z.1 j := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  exact subperiodRetainedStaticTests_of_allowed D F baseline fill z j p hAllowed _ _ _ hFit.1
    (hFit.2.trans (hPin.symm.trans (localTorusPositionProject_lift b.side _).symm))

end
end BoseEinstein
