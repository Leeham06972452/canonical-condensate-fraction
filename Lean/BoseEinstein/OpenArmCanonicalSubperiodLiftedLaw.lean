import BoseEinstein.OpenArmSubperiodOuterPinnedLaw
import BoseEinstein.OpenArmSubperiodLiftedLaw
import BoseEinstein.OpenArmSubperiodFreezeGeometry
import BoseEinstein.OpenArmDynamicSubperiodLaw

/-! # Canonical subperiod lift and the observed cut vertices -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

/-- The mark name in each half is given by its canonical cut assignment. -/
def subperiodCanonicalAssignment {I : Type*} (τ σ : Equiv.Perm I) (d : Fin 2) : Equiv.Perm I :=
  subperiodHalfAt (τ, σ) d

/-- The anchor tag of a sampled canonical arm records its original half and label. -/
def subperiodCanonicalAnchorTag {I : Type*} (τ σ : Equiv.Perm I) (j : I × Fin 2) : I × Fin 2 :=
  ((subperiodCanonicalAssignment τ σ j.2).symm j.1, j.2)

/-- The closed canonical vertex list uses the observed subperiod joints and
one shared phase-zero vertex per mark. -/
def canonicalSubperiodFreezeData (b : Box) (armTime radius regularity clearance : ℝ)
    (anchorCap visitorCap : ℕ) : OpenArmSubperiodFreezeData (SubperiodOuterRecord b)
      (Fin b.particles) (Fin b.particles) b.side where
  duration := armTime
  r := radius
  u := regularity
  clearance := clearance
  anchorCap := anchorCap
  visitorCap := visitorCap
  anchorPosition z j := (subperiodHalfAt z.2 j.2).1 j.1
  markPosition z j _ := z.1.2 j
  markVertexSide _ _ := 0
  markPosition_eq_vertex _ _ _ := rfl
  measurable_anchorPosition j := (measurable_pi_apply j.1).comp
    ((measurable_subperiodHalfAt j.2).fst.comp measurable_snd)
  measurable_markPosition j _ := (measurable_pi_apply j).comp measurable_fst.snd

/-- The start of each pin uses its original anchor tag and the end of
both arms uses the same observed closed mark position. -/
theorem subperiodOuterArmEndpoint_canonical (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) (z : SubperiodOuterRecord b) :
    subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j z =
      (fun _ ↦ (subperiodHalfAt z.2 j.2).1 (subperiodCanonicalAnchorTag τ σ j).1, fun _ ↦ z.1.2 j.1) := by
  rcases j with ⟨i, d⟩
  fin_cases d <;> simp [subperiodOuterArmEndpoint, subperiodCanonicalAnchorTag, subperiodCanonicalAssignment,
    subperiodHalfAt, openArmSingletonEndpoints, subperiodOuterBranchEndpoints, relabelConfiguration_apply]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
  simp only [Fin.cases_succ, relabelConfiguration_apply, Equiv.apply_symm_apply]

/-- Lifted canonical samples preserve the exterior and torus path law,
including all physical heat and interaction factors. -/
theorem map_canonicalSubperiodLiftedLaw (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) :
    let assign := subperiodCanonicalAssignment τ σ
    let endpoint := subperiodOuterArmEndpoint b τ σ assign
    let tag := subperiodCanonicalAnchorTag τ σ
    let κ := openArmLiftedPinnedProductKernel hr endpoint (measurable_subperiodOuterArmEndpoint b τ σ assign) tag
    let W (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → OpenArmPhysicalArm (Fin b.particles × Fin 2))) :=
      subperiodOuterHeat b l r τ σ p.1 * subperiodFreezeWeight assign
        (fun _ _ a ↦ openArmPinnedSamplePath b.side r a.2) (subperiodOuterExterior b) v l r p
    ((subperiodOuterRecordLaw b l ⊗ₘ κ).withDensity W).map (Prod.map id (openArmProjectTaggedArmArray b.side r)) =
      (fixedTwoCutLoopMeasure b v (l + r) τ σ).map (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign) := by
  intro assign endpoint tag κ W
  have hν := subperiodOuterRecordLaw_isFinite b hl
  rw [map_fixedTwoCutLoopMeasure_subperiodOuterPinnedArmArray b v hl hr τ σ assign]
  exact map_subperiodLiftedLaw b v l hr (subperiodOuterRecordLaw b l) assign endpoint
    (measurable_subperiodOuterArmEndpoint b τ σ assign) tag (subperiodOuterExterior b)
      (measurable_subperiodOuterExterior b) (subperiodOuterHeat b l r τ σ) (measurable_subperiodOuterHeat b l r τ σ)

private abbrev CanonicalArm (b : Box) := OpenArmPhysicalArm (Fin b.particles × Fin 2)

private def individualLift (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) : Kernel (SubperiodOuterRecord b) (CanonicalArm b) :=
  (openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j) b.side hr).comap
    (subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j)
    (measurable_subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j)

private instance (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) : IsMarkovKernel (individualLift b hr τ σ j) := by
  unfold individualLift
  infer_instance

/-- Apply the physical branch disintegration to the concrete closed subperiod
ensemble, using the original mark names and measured anchor positions. -/
theorem map_restrict_canonicalSubperiodDynamicFreeze (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalArm b) {S F : Finset (Fin b.particles)} (hFS : F ⊆ S) :
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let assign := subperiodCanonicalAssignment τ σ
    let κ := individualLift b hr τ σ
    let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : CanonicalArm b) :=
      openArmPinnedSamplePath b.side r a.2
    let factor (d : Fin 2) := (subperiodArmPieces F d (assign d) read
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor
        subperiodArmInterval v r
    let w (j : RemainingArm F) (q : (SubperiodOuterRecord b × (FrozenArm F → CanonicalArm b)) × CanonicalArm b) :=
      factor 0 (.inr (.inl j)) q.1 (fun _ ↦ q.2) * factor 1 (.inr (.inl j)) q.1 (fun _ ↦ q.2)
    let heat := subperiodOuterHeat b l r τ σ
    let W (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → CanonicalArm b)) :=
      heat p.1 * subperiodFreezeWeight assign read (subperiodOuterExterior b) v l r p
    let B (z : SubperiodOuterRecord b × (FrozenArm F → CanonicalArm b)) :=
      (heat z.1 * (interactionPathWeight b v l (subperiodOuterExterior b z.1 0) *
        interactionPathWeight b v l (subperiodOuterExterior b z.1 1))) *
        (factor 0 (.inl ()) z (fun _ ↦ fill) * factor 1 (.inl ()) z (fun _ ↦ fill))
    let J (q : (SubperiodOuterRecord b × (FrozenArm F → CanonicalArm b)) × (RemainingArm F → CanonicalArm b)) :=
      (∏ e, factor 0 (.inr (.inr e)) q.1 q.2) * ∏ e, factor 1 (.inr (.inr e)) q.1 q.2
    let ν := subperiodOuterRecordLaw b l
    let record := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
    let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
    let survivor := live.withDensity (fun z y ↦
      (Set.univ.pi (G.allowedArms S F D.markPosition fill z)).indicator (fun a ↦ ∏ j, w j (z, a j)) y)
    (((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict {p | G.terminalSet S D.markPosition p = F}).map
      (exposeFrozenArmArray F) =
        (((record.restrict (G.validRecords S F D.markPosition fill)).withDensity B) ⊗ₘ survivor).withDensity J := by
  intro D G assign κ read factor w heat W B J ν record live survivor
  have : IsFiniteMeasure ν := subperiodOuterRecordLaw_isFinite b hl
  exact map_restrict_subperiod_dynamicFreeze assign read
    (subperiodOuterExterior b) (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
    (measurable_subperiodOuterExterior b) v l hr.le heat (measurable_subperiodOuterHeat b l r τ σ) G hFS
    D.markPosition D.measurable_markPositions fill ν κ

end
end BoseEinstein
