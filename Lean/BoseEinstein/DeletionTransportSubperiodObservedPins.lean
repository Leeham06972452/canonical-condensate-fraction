import BoseEinstein.DeletionTransportSubperiodMeasuredBath
import BoseEinstein.OpenArmSubperiodFreezeSurvival

/-! # Pin separation read from the actual frozen subperiod record -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time)
open scoped Classical

noncomputable section

open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]

/-- The actual frozen lift has its canonical tag and both observed
positions as its projected pins. -/
structure SubperiodObservedFrozenPins
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (z : Ω × (FrozenArm F → CanonicalSubperiodLift b)) : Prop where
  assignment : ∀ i, (z.2 i).1 = subperiodCanonicalAnchorTag τ σ i.val
  anchor : ∀ i, openArmPinnedSamplePath b.side D.duration (z.2 i).2 0 0 =
    D.anchorPosition z.1 (z.2 i).1
  mark : ∀ i, openArmPinnedSamplePath b.side D.duration (z.2 i).2 1 0 =
    D.markPosition z.1 i.val.1 i.val.2

/-- The frozen restrictions of a genuine pinned record fit the observed
vertices, regardless of how its remaining coordinates are filled. -/
theorem SubperiodObservedFrozenPins.of_recordFits
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (z : Ω × (FrozenArm F → CanonicalSubperiodLift b)) (y : RemainingArm F → CanonicalSubperiodLift b)
    (h : D.RecordFits (fun s ↦ (subperiodCanonicalAssignment τ σ s).symm)
      (z.1, splitArmRecord F (D.markPosition z.1) z.2 y)) :
    SubperiodObservedFrozenPins D τ σ F z := by
  let sample := (z.1, splitArmRecord F (D.markPosition z.1) z.2 y)
  have hRec (i : FrozenArm F) : (sample.2 i.val.1 i.val.2).1 = z.2 i := by
    simp only [sample, splitArmRecord, dite_eq_left i.property]
  have hPin (i : FrozenArm F) : OpenArmSubperiodFreezeData.pinSample sample i.val = (z.2 i).2 :=
    congrArg Prod.snd (hRec i)
  constructor
  · intro i
    simpa only [← hRec i, subperiodCanonicalAnchorTag] using h.assignment i.val.1 i.val.2
  · intro i
    rw [openArmPinnedSamplePath_apply, ← hPin i]
    change localTorusPositionProject b.side (D.armPath sample i.val 0) = _
    rw [D.armPath_zero h, hPin i, ← hRec i]
    exact (h.anchor i.val.1 i.val.2).trans
      (congrArg (D.anchorPosition z.1) (h.assignment i.val.1 i.val.2).symm)
  · intro i
    rw [openArmPinnedSamplePath_apply, ← hPin i]
    change localTorusPositionProject b.side (D.armPath sample i.val 1) = _
    rw [D.armPath_one h]
    exact (h.endpoint i.val.1 i.val.2).trans (h.mark i.val.1 i.val.2)

private theorem canonicalAnchorTag_injective {I : Type*} (τ σ : Equiv.Perm I) :
    Function.Injective (subperiodCanonicalAnchorTag τ σ) := by
  intro j k h
  have hs := congrArg (fun i : I × Fin 2 ↦ i.2) h
  change j.2 = k.2 at hs
  have hi : (subperiodCanonicalAssignment τ σ j.2).symm j.1 =
      (subperiodCanonicalAssignment τ σ k.2).symm k.1 := congrArg Prod.fst h
  rw [← hs] at hi
  exact Prod.ext ((subperiodCanonicalAssignment τ σ j.2).symm.injective hi) hs

set_option maxHeartbeats 1000000 in
/-- The passing Rule 3 test separates both candidate pins from the
actual frozen visitor pins. Same-half membership gives the anchor
phase, and frozen versus retained membership gives distinct identities. -/
theorem subperiodLocalFrozenBath_pinGap_of_staticTests
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩)
    (hEnd : p.2 0 = D.markPosition z.1 j.val.1 j.val.2)
    (hPins : SubperiodObservedFrozenPins D τ σ F z) :
    let a := localTorusPositionLift b.side (p.1 0)
    let x := deletionTerminalArmEnd b.side a (p.2 0)
    subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val) a x →
    ∀ (i : subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r) (pin : Bool),
      D.clearance < torusDistance b.side (subperiodBufferPosition p pin)
        (openArmPinnedSamplePath b.side D.duration (z.2 i).2 (subperiodBufferPin pin) 0) := by
  intro a x hStatic i pin
  let E := D.markPosition z.1
  let record := splitArmRecord F E z.2 (fun _ ↦ fill)
  let C := (D.dynamicGeometry baseline).recordedContext z.1 F E fill z.2
  let q : CanonicalSubperiodLift b × Torus b.side :=
    ((subperiodCanonicalAnchorTag τ σ j.val, a, x, 0), E j.val.1 j.val.2)
  let paths := frozenCollection C.exteriorPieces C.armPieces record F
  let vertices := frozenCollection C.exteriorVertices C.armVertices record F
  let f := i.val
  have h : ¬ C.laterArmBad paths vertices j.val.1 j.val.2 q := hStatic.2.2.2
  have hName : j.val.1 ≠ f.val.1 := fun e ↦ j.property (by rw [e]; exact f.property)
  have hSide : j.val.2 = f.val.2 := (Finset.mem_filter.mp i.property).2.1
  have hAnchor : openArmPhysicalAnchor b.side q.1 = p.1 0 := localTorusPositionProject_lift b.side _
  have hNo (v : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)) (hv : v ∈ vertices) :
      ¬ C.frozenVertexTooClose j.val.1 j.val.2 q v :=
    fun hClose ↦ h (Or.inr (Or.inr ⟨v, hv, hClose⟩))
  cases pin
  · let v : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles) := .inl (z.2 f).1
    have hv : v ∈ vertices := by
      apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨(z.2 f).1, Finset.mem_univ _, rfl⟩
    have hDistinct : C.anchorTooClose q.1 v → False := by
      intro hc
      exact hNo v hv (Or.inl hc)
    apply lt_of_not_ge
    intro hDist
    apply hDistinct
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro he
      change (Sum.inl (subperiodCanonicalAnchorTag τ σ j.val) :
          OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)) = Sum.inl (z.2 f).1 at he
      have hTag := Sum.inl.inj he
      rw [hPins.assignment f] at hTag
      exact hName (congrArg Prod.fst (canonicalAnchorTag_injective τ σ hTag))
    · change (if j.val.2 = 0 then (0 : Fin 3) else 2) =
        (if (z.2 f).1.2 = 0 then (0 : Fin 3) else 2)
      rw [hPins.assignment f, hSide]
      rfl
    · change torusDistance b.side (openArmPhysicalAnchor b.side q.1) (D.anchorPosition z.1 (z.2 f).1) ≤ D.clearance
      rw [hAnchor, ← hPins.anchor f]
      exact hDist
  · let v : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles) :=
      .inr (f.val.1, D.markVertexSide f.val.1 f.val.2)
    have hv : v ∈ vertices := by
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨f.val.1, f.property, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨f.val.2, Finset.mem_univ _, ?_⟩
      change v ∈ {Sum.inl _, Sum.inr (f.val.1, D.markVertexSide f.val.1 f.val.2)}
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    apply lt_of_not_ge
    intro hDist
    apply hNo v hv
    right
    refine ⟨⟨?_, rfl⟩, ?_⟩
    · intro he
      change (Sum.inr (j.val.1, D.markVertexSide j.val.1 j.val.2) :
          OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)) =
        Sum.inr (f.val.1, D.markVertexSide f.val.1 f.val.2) at he
      have hv := Sum.inr.inj he
      have hIds := congrArg (fun a : Fin b.particles × Fin 2 ↦ a.1) hv
      exact hName hIds
    · change torusDistance b.side (D.markPosition z.1 j.val.1 j.val.2)
        (D.markPosition z.1 f.val.1 (D.markVertexSide f.val.1 f.val.2)) ≤ D.clearance
      rw [← hEnd, D.markPosition_eq_vertex, ← hPins.mark f]
      exact hDist

end
end BoseEinstein
