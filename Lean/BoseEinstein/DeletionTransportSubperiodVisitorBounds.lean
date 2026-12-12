import BoseEinstein.DeletionTransportSubperiodLocalBathWeight

/-! # The visitor cap and frozen regularity of the local bath -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped Classical

noncomputable section

open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]
  (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
  (F : Finset (Fin b.particles))
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)
  (z : Ω × (FrozenArm F → CanonicalSubperiodLift b)) (j : RemainingArm F)

set_option maxHeartbeats 1200000 in
/-- The actual recorded visitor test bounds the size of the local frozen
bath and certifies regularity of every trajectory on that list. -/
theorem subperiodLocalFrozenBath_staticTests (ht : 0 < D.duration)
    (tag : Fin b.particles × Fin 2) (a x : Point)
    (hStatic : subperiodRetainedStaticTests D F baseline fill z j tag a x) :
    let H := subperiodLocalFrozenBath F D.duration z.2 j (deletionTerminalArmAnchor b.side a) D.r
    H.card ≤ D.visitorCap ∧
      ∀ i : H, MarkedSegment.RegularPiece D.u
        (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 s) :
          Position)) (Icc 0 D.duration) := by
  intro H
  let E := D.markPosition z.1
  let record := splitArmRecord F E z.2 (fun _ ↦ fill)
  let C := (D.dynamicGeometry baseline).recordedContext z.1 F E fill z.2
  let p : CanonicalSubperiodLift b := (tag, a, x, 0)
  let q := (p, E j.val.1 j.val.2)
  let paths := frozenCollection C.exteriorPieces C.armPieces record F
  let vertices := frozenCollection C.exteriorVertices C.armVertices record F
  have h : ¬ C.laterArmBad paths vertices j.val.1 j.val.2 q := hStatic.2.2.2
  have hCap : (paths.filter (C.visits p)).card ≤ C.visitorCap :=
    Nat.le_of_not_gt (fun he ↦ h (Or.inl he))
  have hRec (i : FrozenArm F) : (record i.val.1 i.val.2).1 = z.2 i := by
    simp only [record, splitArmRecord, dite_eq_left i.property]
  have hPiece (i : FrozenArm F) : i.val ∈ paths :=
    (D.mem_frozenPieceIds_iff F record i.val).mpr i.property
  have hVisits (i : H) : C.visits p i.val.val := by
    obtain ⟨_, s, hs⟩ := (Finset.mem_filter.mp i.property).2
    have hm : D.duration * (s : ℝ) ∈ Icc (0 : ℝ) D.duration :=
      ⟨mul_nonneg ht.le s.property.1, mul_le_of_le_one_right ht.le s.property.2⟩
    have hc : openArmElapsedClock D.duration (D.duration * (s : ℝ)) = s := by
      apply Subtype.ext
      rw [openArmElapsedClock_val ht hm, mul_comm, mul_div_cancel_right₀ _ ht.ne']
    refine ⟨D.duration * (s : ℝ), hm, ?_⟩
    change torusDistance b.side (deletionTerminalArmAnchor b.side a)
      (localTorusPositionProject b.side (leg D.duration (record i.val.val.1 i.val.val.2).1.2.1
        (record i.val.val.1 i.val.val.2).1.2.2.1 (record i.val.val.1 i.val.val.2).1.2.2.2
        (openArmElapsedClock D.duration (D.duration * (s : ℝ))))) < _
    rw [hRec i.val, hc]
    rwa [openArmPinnedSamplePath_apply] at hs
  constructor
  · exact (Finset.card_le_card_of_injOn (fun i : FrozenArm F ↦ i.val)
      (t := paths.filter (C.visits p)) (fun i hi ↦ Finset.mem_filter.mpr ⟨hPiece i, hVisits ⟨i, hi⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans hCap
  · intro i
    have hR : ¬ C.pieceIrregular i.val.val := fun hBad ↦
      h (Or.inr (Or.inl ⟨i.val.val, hPiece i.val, hVisits i, hBad⟩))
    change ¬ ¬ MarkedSegment.RegularPiece D.u
      (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval D.duration (openArmElapsedClock D.duration)
        (record i.val.val.1 i.val.val.2).1.2 s) : Position)) (Icc 0 D.duration) at hR
    rw [hRec i.val] at hR
    exact not_not.mp hR

end
end BoseEinstein
