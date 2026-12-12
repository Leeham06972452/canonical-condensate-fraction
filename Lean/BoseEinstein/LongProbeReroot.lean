import BoseEinstein.ClosedCycleInsertion
import BoseEinstein.TorusHeatConvolution
import BoseEinstein.SingletonFreeLaw

/-!
# Disintegrating a marked root at a fixed closing permutation

Keep the entire midpoint configuration and the two branch samples of every
unmarked particle. In the remaining variables only the marked root and its
two pinned bridges vary. The marked particle has one anchor in each
midpoint configuration, with the second determined by the closing
permutation.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- Rebuild the full loop from the exterior, the marked root, and its
two independent winding and noise variables. -/
def replantLoopRoot (b : Box) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (q : LoopPathSample (b.withParticles m)) (Y X : Configuration (b.withParticles 1))
    (r : LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1)) : LoopPathSample b :=
  (splitLoopPathSample b e).symm (q, ((X, Y), r))

/-- The midpoint at the other end of the two oriented half paths. -/
def replantPermutedMidpoint (b : Box) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (q : LoopPathSample (b.withParticles m))
    (Y : Configuration (b.withParticles 1)) :
    Configuration (b.withParticles m) × Configuration (b.withParticles 1) :=
  splitCycleConfiguration b e
    (relabelConfiguration b σ ((splitCycleConfiguration b e).symm (q.1.2, Y)))

/-- Free Gaussian weight of the unchanged branches, with the permuted
midpoint reconstructed from the exterior data. -/
def replantExteriorFreeWeight (b : Box) (t : ℝ) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (q : LoopPathSample (b.withParticles m)) (Y : Configuration (b.withParticles 1)) : ℝ≥0∞ :=
  freeLoopBranchWeight (b.withParticles m) t q.1 q.2.1 *
    freeLoopBranchWeight (b.withParticles m) t
      (q.1.1, (replantPermutedMidpoint b e σ q Y).1) q.2.2

/-- Product of the two unnormalized free pinned-bridge densities. Both
branches are oriented outward from the root, as in the canonical loop law. -/
def probeArmPairWeight (b : Box) (s t : ℝ)
    (Y Z X : Configuration (b.withParticles 1))
    (r : LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1)) : ℝ≥0∞ :=
  freeLoopBranchWeight (b.withParticles 1) s (X, Y) r.1 *
    freeLoopBranchWeight (b.withParticles 1) t (X, Z) r.2

private theorem freeLoopBranchWeight_split_probe (b : Box) (t : ℝ)
    {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (p : LabelledEndpoints b) (r : LoopBranch b) :
    freeLoopBranchWeight b t p r =
      freeLoopBranchWeight (b.withParticles m) t (splitLoopEndpoints b e p).1
          (splitLoopBranch b e r).1 *
        freeLoopBranchWeight (b.withParticles 1) t (splitLoopEndpoints b e p).2
          (splitLoopBranch b e r).2 := by
  change displacementPDF b t (windingDisplacement b p r.1) =
    displacementPDF (b.withParticles m) t
      (windingDisplacement (b.withParticles m) (splitLoopEndpoints b e p).1
        (splitPi (directionPartition e) r.1).1) *
    displacementPDF (b.withParticles 1) t
      (windingDisplacement (b.withParticles 1) (splitLoopEndpoints b e p).2
        (splitPi (directionPartition e) r.1).2)
  simpa only [splitLoopEndpoints_fst, splitLoopEndpoints_snd] using
    displacementPDF_split b e t p r.1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- For a fixed permutation the Gaussian density splits at the marked
root, even when the other anchor belongs to a different label. -/
theorem freeLoopSampleWeight_replantLoopRoot (b : Box) (t : ℝ) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (q : LoopPathSample (b.withParticles m)) (Y X : Configuration (b.withParticles 1))
    (r : LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1)) :
    freeLoopSampleWeight b t σ (replantLoopRoot b e q Y X r) =
      replantExteriorFreeWeight b t e σ q Y *
        probeArmPairWeight b t t Y (replantPermutedMidpoint b e σ q Y).2 X r := by
  let E := splitLoopPathSample b e
  let C := splitCycleConfiguration b e
  let P := replantLoopRoot b e q Y X r
  have hP : E P = (q, ((X, Y), r)) := E.apply_symm_apply _
  have hEnd : splitLoopEndpoints b e P.1 = (q.1, (X, Y)) :=
    congrArg (fun p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles 1) ↦
      (p.1.1, p.2.1)) hP
  have hX : C P.1.1 = (q.1.1, X) :=
    congrArg (fun p : LabelledEndpoints (b.withParticles m) ×
      LabelledEndpoints (b.withParticles 1) ↦ (p.1.1, p.2.1)) hEnd
  have hY : C P.1.2 = (q.1.2, Y) :=
    congrArg (fun p : LabelledEndpoints (b.withParticles m) ×
      LabelledEndpoints (b.withParticles 1) ↦ (p.1.2, p.2.2)) hEnd
  have hR₁ : splitLoopBranch b e P.2.1 = (q.2.1, r.1) :=
    congrArg (fun p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles 1) ↦
      (p.1.2.1, p.2.2.1)) hP
  have hR₂ : splitLoopBranch b e P.2.2 = (q.2.2, r.2) :=
    congrArg (fun p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles 1) ↦
      (p.1.2.2, p.2.2.2)) hP
  have hMid : P.1.2 = C.symm (q.1.2, Y) := C.toEquiv.eq_symm_apply.mpr hY
  let Z := replantPermutedMidpoint b e σ q Y
  have hZ : C (relabelConfiguration b σ P.1.2) = Z := by
    rw [hMid]
    rfl
  have hEnd₂ : splitLoopEndpoints b e (P.1.1, relabelConfiguration b σ P.1.2) =
      ((q.1.1, Z.1), (X, Z.2)) := by
    change (((C P.1.1).1, (C (relabelConfiguration b σ P.1.2)).1),
      ((C P.1.1).2, (C (relabelConfiguration b σ P.1.2)).2)) = _
    rw [hX, hZ]
  change freeLoopSampleWeight b t σ P = _
  rw [freeLoopSampleWeight, freeLoopBranchWeight_split_probe b t e,
    freeLoopBranchWeight_split_probe b t e (P.1.1, relabelConfiguration b σ P.1.2),
    hEnd, hEnd₂, hR₁, hR₂]
  unfold replantExteriorFreeWeight probeArmPairWeight
  change _ = (_ * freeLoopBranchWeight (b.withParticles m) t (q.1.1, Z.1) q.2.2) *
    (_ * freeLoopBranchWeight (b.withParticles 1) t (X, Z.2) r.2)
  ac_rfl

/-- Interaction factor at the physical paths in the reassembled sample.
A further path observable can carry a nonnegative external field. -/
def replantInteractionWeight (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) : ℝ≥0∞ :=
  interactionPathWeight b v t (loopBranchPath b t p.1 p.2.1) *
    interactionPathWeight b v t
      (loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2)

theorem loopSampleWeight_eq_free_mul_replantInteractionWeight (b : Box) (v : Interaction)
    (t : ℝ) (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    loopSampleWeight b v t σ p =
      freeLoopSampleWeight b t σ p * replantInteractionWeight b v t σ p := by
  unfold loopSampleWeight loopBranchWeight freeLoopSampleWeight freeLoopBranchWeight
    replantInteractionWeight
  ac_rfl

private theorem sfinite_probeLoopBranchReference (b : Box) : SFinite (loopBranchReference b) := by
  infer_instance

private theorem lintegral_replantLoopRoot_reference (b : Box) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) {F : LoopPathSample b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂loopPathReference b) =
      ∫⁻ q, ∫⁻ Y : Configuration (b.withParticles 1), ∫⁻ X : Configuration (b.withParticles 1),
        ∫⁻ r, F (replantLoopRoot b e q Y X r)
          ∂(loopBranchReference (b.withParticles 1)).prod (loopBranchReference (b.withParticles 1))
          ∂volume ∂volume ∂loopPathReference (b.withParticles m) := by
  let B := b.withParticles 1
  let A := b.withParticles m
  let E := splitLoopPathSample b e
  let ν := (loopBranchReference B).prod (loopBranchReference B)
  let μ : Measure (Configuration B) := volume
  have hE := (measurePreserving_splitLoopPathSample b e).symm E
  let _ := sfinite_loopPathReference A
  let _ := sfinite_loopPathReference B
  let _ := sfinite_probeLoopBranchReference B
  have hFE : Measurable (F ∘ E.symm) := hF.comp E.symm.measurable
  calc
    _ = ∫⁻ p, F (E.symm p) ∂(loopPathReference A).prod (loopPathReference B) :=
      (hE.lintegral_comp_emb E.symm.measurableEmbedding F).symm
    _ = ∫⁻ q, ∫⁻ p, F (E.symm (q, p)) ∂loopPathReference B ∂loopPathReference A :=
      lintegral_prod _ hFE.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro q
      let G (p : LoopPathSample B) := F (E.symm (q, p))
      have hG : Measurable G := hFE.comp (measurable_const.prodMk measurable_id)
      let H (p : LabelledEndpoints B) := ∫⁻ r, G (p, r) ∂ν
      have hH : Measurable H := hG.lintegral_prod_right'
      change (∫⁻ p, G p ∂(μ.prod μ).prod ν) =
        ∫⁻ Y, ∫⁻ X, ∫⁻ r, G ((X, Y), r) ∂ν ∂μ ∂μ
      rw [lintegral_prod _ hG.aemeasurable]
      change (∫⁻ p, H p ∂μ.prod μ) = _
      rw [lintegral_prod _ hH.aemeasurable]
      exact lintegral_lintegral_swap hH.aemeasurable

set_option maxHeartbeats 750000 in
/-- Exact disintegration of any nonnegative test at a marked root of a
fixed permutation. The exterior variables are shared by the two pinned
arms and are integrated only after the new root and its bridges. -/
theorem lintegral_fixedPermutationLoopMeasure_replantRoot (b : Box) (v : Interaction)
    (t : ℝ) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    {F : LoopPathSample b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂fixedPermutationLoopMeasure b v t σ) =
      ∫⁻ q, ∫⁻ Y : Configuration (b.withParticles 1), ∫⁻ X : Configuration (b.withParticles 1),
        ∫⁻ r, let p := replantLoopRoot b e q Y X r
          replantExteriorFreeWeight b t e σ q Y *
            probeArmPairWeight b t t Y (replantPermutedMidpoint b e σ q Y).2 X r *
              replantInteractionWeight b v t σ p * F p
          ∂(loopBranchReference (b.withParticles 1)).prod (loopBranchReference (b.withParticles 1))
          ∂volume ∂volume ∂loopPathReference (b.withParticles m) := by
  have hW := measurable_loopSampleWeight b v t σ
  rw [fixedPermutationLoopMeasure, lintegral_withDensity_eq_lintegral_mul _ hW hF]
  rw [lintegral_replantLoopRoot_reference b e (hW.mul hF)]
  apply lintegral_congr
  intro q
  apply lintegral_congr
  intro Y
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro r
  simp only [Pi.mul_apply]
  rw [loopSampleWeight_eq_free_mul_replantInteractionWeight, freeLoopSampleWeight_replantLoopRoot]

theorem measurable_freeLoopBranchWeight_fixed (b : Box) (t : ℝ)
    (p : LabelledEndpoints b) : Measurable (freeLoopBranchWeight b t p) := by
  exact (measurable_of_countable
    (fun n : Direction b → ℤ ↦ displacementPDF b t (windingDisplacement b p n))).comp measurable_fst

theorem lintegral_freeLoopBranchWeight_eq_freeHeat (b : Box) (t : ℝ)
    (p : LabelledEndpoints b) :
    (∫⁻ r, freeLoopBranchWeight b t p r ∂loopBranchReference b) =
      ∏ i : Fin b.particles, freeTorusHeatKernel b.side t (p.1 i) (p.2 i) := by
  rw [lintegral_prod _ (measurable_freeLoopBranchWeight_fixed b t p).aemeasurable,
    ← bridgeEndpointKernel_const_one_eq_prod]
  unfold bridgeEndpointKernel bridgeWeightAverage freeLoopBranchWeight
  simp only [lintegral_const, measure_univ, mul_one]
  exact lintegral_count _

/-- With the two anchors fixed, the independent pinned branches produce
the product of the torus heat densities at the inserted root. -/
theorem lintegral_probeArmPairWeight (b : Box) (s t : ℝ)
    (Y Z X : Configuration (b.withParticles 1)) :
    (∫⁻ r, probeArmPairWeight b s t Y Z X r
        ∂(loopBranchReference (b.withParticles 1)).prod (loopBranchReference (b.withParticles 1))) =
      freeTorusHeatKernel b.side s (X 0) (Y 0) * freeTorusHeatKernel b.side t (X 0) (Z 0) := by
  let A := b.withParticles 1
  let _ := sfinite_probeLoopBranchReference A
  unfold probeArmPairWeight
  rw [lintegral_prod_mul (measurable_freeLoopBranchWeight_fixed A s (X, Y)).aemeasurable
    (measurable_freeLoopBranchWeight_fixed A t (X, Z)).aemeasurable,
    lintegral_freeLoopBranchWeight_eq_freeHeat, lintegral_freeLoopBranchWeight_eq_freeHeat]
  simp

end
end BoseEinstein

