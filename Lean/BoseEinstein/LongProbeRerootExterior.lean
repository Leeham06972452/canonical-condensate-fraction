import BoseEinstein.LongProbeReroot
import BoseEinstein.RootedCycleCoordinates

/-!
# The exterior interaction in the marked root disintegration
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- In the ordered cycle coordinates the permuted anchor is the midpoint
coordinate of the successor of the distinguished root. -/
theorem replantPermutedMidpoint_eq_rootedCycleNext (b : Box) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (he : e (.inr 0) = root)
    (q : LoopPathSample (b.withParticles m)) (Y : Configuration (b.withParticles 1)) :
    let M := (splitCycleConfiguration b e).symm (q.1.2, Y)
    (replantPermutedMidpoint b e σ q Y).2 0 =
      (splitCycleConfiguration b (rootedCyclePartitionEquiv σ root) M).2
        (finRotate (rootedCycleLength σ root) ⟨0, rootedCycleLength_pos σ root⟩) := by
  intro M
  simp only [replantPermutedMidpoint, splitCycleConfiguration_snd, restrictConfiguration,
    Function.comp_apply, relabelConfiguration_apply, he]
  have hNext := apply_rootedCyclePartitionEquiv_inr σ root ⟨0, rootedCycleLength_pos σ root⟩
  have hRoot : rootedCyclePartitionEquiv σ root (.inr ⟨0, rootedCycleLength_pos σ root⟩) = root := by
    simp only [rootedCyclePartitionEquiv_inr, rootedCycleIndexEquiv_zero]
  rw [hRoot] at hNext
  exact congrArg M hNext

private theorem restrict_probeBranchPath (b : Box) (t : ℝ) {k : ℕ}
    (a : Fin k → Fin b.particles) (p : LabelledEndpoints b) (r : LoopBranch b) :
    restrictConfigurationPath b a (loopBranchPath b t p r) =
      loopBranchPath (b.withParticles k) t (restrictEndpoints b a p)
        (fun i ↦ r.1 (a i.1, i.2), fun i ↦ r.2 (a i.1, i.2)) := by
  rw [loopBranchPath, restrict_bridgeTrajectory, loopBranchPath]
  have hW := funext (restrict_windingDisplacement b a p r.1)
  rw [hW]
  rfl

/-- These are the two fixed exterior paths in the marked root fiber. -/
def replantExteriorPaths (b : Box) (t : ℝ) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (q : LoopPathSample (b.withParticles m))
    (Y : Configuration (b.withParticles 1)) :
    ConfigurationPath m b.side × ConfigurationPath m b.side :=
  (loopBranchPath (b.withParticles m) t q.1 q.2.1,
    loopBranchPath (b.withParticles m) t (q.1.1, (replantPermutedMidpoint b e σ q Y).1) q.2.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The restrictions of the full physical paths really are independent
of the new root and of both new bridge samples. -/
theorem restrict_replantLoopRoot_paths (b : Box) (t : ℝ) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (q : LoopPathSample (b.withParticles m)) (Y X : Configuration (b.withParticles 1))
    (r : LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1)) :
    let p := replantLoopRoot b e q Y X r
    (restrictConfigurationPath b (bathLabelEmbedding e) (loopBranchPath b t p.1 p.2.1),
      restrictConfigurationPath b (bathLabelEmbedding e)
        (loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2)) =
      replantExteriorPaths b t e σ q Y := by
  let E := splitLoopPathSample b e
  let C := splitCycleConfiguration b e
  let P := replantLoopRoot b e q Y X r
  let a := bathLabelEmbedding e
  have hP : E P = (q, ((X, Y), r)) := E.apply_symm_apply _
  have hEnd : splitLoopEndpoints b e P.1 = (q.1, (X, Y)) :=
    congrArg (fun p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles 1) ↦
      (p.1.1, p.2.1)) hP
  have hFirst : (C P.1.1).1 = q.1.1 :=
    congrArg (fun p : LabelledEndpoints (b.withParticles m) ×
      LabelledEndpoints (b.withParticles 1) ↦ p.1.1) hEnd
  have hY : C P.1.2 = (q.1.2, Y) :=
    congrArg (fun p : LabelledEndpoints (b.withParticles m) ×
      LabelledEndpoints (b.withParticles 1) ↦ (p.1.2, p.2.2)) hEnd
  have hR₁ : (splitLoopBranch b e P.2.1).1 = q.2.1 :=
    congrArg (fun p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles 1) ↦
      p.1.2.1) hP
  have hR₂ : (splitLoopBranch b e P.2.2).1 = q.2.2 :=
    congrArg (fun p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles 1) ↦
      p.1.2.2) hP
  have hMid : P.1.2 = C.symm (q.1.2, Y) := C.toEquiv.eq_symm_apply.mpr hY
  have hEnd₂ : (splitLoopEndpoints b e (P.1.1, relabelConfiguration b σ P.1.2)).1 =
      (q.1.1, (replantPermutedMidpoint b e σ q Y).1) := by
    change ((C P.1.1).1, (C (relabelConfiguration b σ P.1.2)).1) = _
    rw [hFirst, hMid]
    rfl
  have hBranch (p : LabelledEndpoints b) (u : LoopBranch b) :
      restrictConfigurationPath b a (loopBranchPath b t p u) =
        loopBranchPath (b.withParticles m) t (splitLoopEndpoints b e p).1
          (splitLoopBranch b e u).1 := by
    rw [splitLoopEndpoints_fst, splitLoopBranch_fst]
    exact restrict_probeBranchPath b t a p u
  dsimp only
  change (restrictConfigurationPath b a (loopBranchPath b t P.1 P.2.1),
    restrictConfigurationPath b a
      (loopBranchPath b t (P.1.1, relabelConfiguration b σ P.1.2) P.2.2)) = _
  rw [hBranch, hBranch, hEnd, hEnd₂, hR₁, hR₂]
  rfl

/-- The old interaction is bounded by the interaction on the fixed
exterior data alone. -/
theorem replantInteractionWeight_le_exterior (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 ≤ t) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (q : LoopPathSample (b.withParticles m))
    (Y X : Configuration (b.withParticles 1))
    (r : LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1)) :
    replantInteractionWeight b v t σ (replantLoopRoot b e q Y X r) ≤
      interactionPathWeight (b.withParticles m) v t (replantExteriorPaths b t e σ q Y).1 *
        interactionPathWeight (b.withParticles m) v t (replantExteriorPaths b t e σ q Y).2 := by
  let p := replantLoopRoot b e q Y X r
  let ω₁ := loopBranchPath b t p.1 p.2.1
  let ω₂ := loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2
  let a := bathLabelEmbedding e
  have h := restrict_replantLoopRoot_paths b t e σ q Y X r
  change (restrictConfigurationPath b a ω₁, restrictConfigurationPath b a ω₂) = _ at h
  rw [← h]
  exact mul_le_mul' (interactionPathWeight_le_restrict b v ht a ω₁)
    (interactionPathWeight_le_restrict b v ht a ω₂)

/-- On the event that the new legs avoid all contacts, the interaction
is exactly the same fixed exterior factor. -/
theorem replantInteractionWeight_eq_exterior_of_separated (b : Box) (v : Interaction) (t : ℝ)
    {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (q : LoopPathSample (b.withParticles m))
    (Y X : Configuration (b.withParticles 1))
    (r : LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1))
    (hSep : replantLoopRoot b e q Y X r ∈ separatedLoopInsertion b v t σ (bathLabelEmbedding e)) :
    replantInteractionWeight b v t σ (replantLoopRoot b e q Y X r) =
      interactionPathWeight (b.withParticles m) v t (replantExteriorPaths b t e σ q Y).1 *
        interactionPathWeight (b.withParticles m) v t (replantExteriorPaths b t e σ q Y).2 := by
  let p := replantLoopRoot b e q Y X r
  let ω₁ := loopBranchPath b t p.1 p.2.1
  let ω₂ := loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2
  let a := bathLabelEmbedding e
  have h := restrict_replantLoopRoot_paths b t e σ q Y X r
  change (restrictConfigurationPath b a ω₁, restrictConfigurationPath b a ω₂) = _ at h
  rw [← h]
  change interactionPathWeight b v t ω₁ * interactionPathWeight b v t ω₂ = _
  rw [interactionPathWeight_eq_bath_of_avoids b v t a ω₁ hSep.1,
    interactionPathWeight_eq_bath_of_avoids b v t a ω₂ hSep.2]

end
end BoseEinstein

