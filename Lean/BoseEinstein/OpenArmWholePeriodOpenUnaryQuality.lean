import BoseEinstein.OpenArmWholePeriodCanonicalEdgeBound
import BoseEinstein.WholePeriodArmQualityFromFreeze

/-! The crossed record's deterministic tests and the full 6r arm chord. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootNormalizedArmKernel_apply from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "H" => s.physicalFreezeLayout r u clearance cap visitors
local notation "T" => s.armDuration.val
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "normalized" => s.openRootNormalizedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "geom" => s.openRootPhysicalFreezeGeometry t.root x r u clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms geom Finset.univ F ends fill
local notation "pin" => s.openRootAcceptedPins t x y

set_option maxHeartbeats 1250000 in
/-- On a positive unary branch a witness passes the actual tests at the
original physical arm name and the true split anchor. -/
theorem exists_openRootAllowed_fitted (z : Z) (j : R) (hNZ : tested j z univ ≠ 0) :
    ∃ a ∈ allowed z j, a.1 = s.freezeArmIndex j.val ∧ openArmPhysicalAnchor b.side a = (pin z j).1 0 := by
  let p := (s.splitRootExposed t.root).symm ((if (s.freezeArmIndex j.val).2 then y else x), z.1.1)
  have hTag : ∀ᵐ a ∂s.openRootFreezeArmKernel t.root x y j.val z.1, a.1 = s.freezeArmIndex j.val :=
    (s.freezeArmKernel_pins_ae j.val (p, fun _ ↦ 0)).mono (fun _ h ↦ h.1)
  have hTestTag : ∀ᵐ a ∂tested j z, a.1 = s.freezeArmIndex j.val :=
    (Measure.absolutelyContinuous_of_le (s.openRootTestedArmKernel_le t v x y r u clearance cap visitors fill z j)).ae_le hTag
  have hNormTag : ∀ᵐ a ∂normalized j z, a.1 = s.freezeArmIndex j.val := by
    erw [openRootNormalizedArmKernel_apply s t x y r u clearance cap visitors fill v z j, ite_eq_right hNZ]
    exact Measure.ae_smul_measure hTestTag _
  obtain ⟨a, ⟨ha, hAnchor⟩, haTag⟩ := ((s.openRootNormalizedArm_allowed_ae t v x y r u clearance cap visitors fill z j hNZ).and hNormTag).exists
  exact ⟨a, ha, haTag, hAnchor.trans (s.openRootAcceptedPins_anchor t x y z j).symm⟩

theorem openRootAcceptedPins_dist_le_of_tested_ne_zero (z : Z) (j : R) (hNZ : tested j z univ ≠ 0) :
    torusDistance b.side ((pin z j).1 0) ((pin z j).2 0) ≤ 6 * r := by
  obtain ⟨a, ha, _, hAnchor⟩ := s.exists_openRootAllowed_fitted t v x y r u clearance cap visitors fill z j hNZ
  let C := (geom).recordedContext z.1 F (ends z.1) fill z.2
  have hPass : ¬ C.initialArmBad (a, ends z.1 j.val.1 j.val.2) := (ha (Finset.mem_univ _)).1
  by_contra h
  apply hPass
  apply Or.inr ∘ Or.inr ∘ Or.inl
  change 6 * r < torusDistance b.side (openArmPhysicalAnchor b.side a) (ends z.1 j.val.1 j.val.2)
  rw [hAnchor, ← s.openRootAcceptedPins_mark t x y z j]
  exact lt_of_not_ge h

omit [Fintype s.Exterior] in
private theorem physicalFreezeElementaryInterval_subset (J : Set ℝ) (hJ : J ∈ s.physicalFreezeElementaryIntervals) :
    J ⊆ Icc 0 T := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
  intro p hp
  have hi : i.val + 1 ≤ halfPieces k :=
    (Nat.succ_le_of_lt i.isLt).trans (le_of_eq s.pieceCount)
  have hi' : (i.val : ℝ) + 1 ≤ halfPieces k := by exact_mod_cast hi
  exact ⟨(mul_nonneg (Nat.cast_nonneg _) s.halfTime.property.le).trans hp.1,
    hp.2.trans (s.armDuration_val ▸ mul_le_mul_of_nonneg_right hi' s.halfTime.property.le)⟩

set_option maxHeartbeats 1600000 in
/-- Replacing a passing lift by a good lift at the same pinned label and
anchor preserves every actual crossed test. The frozen record is fixed. -/
theorem openRootAllowed_of_same_anchor_quality (z : Z) (j : R) (a a' : s.FreezeArm)
    (ha : a ∈ allowed z j) (hTag : a'.1 = a.1) (hAnchor : openArmPhysicalAnchor b.side a' = openArmPhysicalAnchor b.side a)
    (hReg : ¬ (H).context.armIrregular a') (hConf : ¬ (H).context.armUnconfined a') : a' ∈ allowed z j := by
  let C := (geom).recordedContext z.1 F (ends z.1) fill z.2
  let D := splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill)
  let p := (a, ends z.1 j.val.1 j.val.2)
  let p' := (a', ends z.1 j.val.1 j.val.2)
  have hPass := ha (Finset.mem_univ j.val.1)
  have hClose (z₀ : s.PhysicalFreezeVertex) : C.anchorTooClose a' z₀ ↔ C.anchorTooClose a z₀ := by
    change ((s.physicalFreezeAnchor a'.1 ≠ z₀ ∧ _) ∧ torusDistance b.side (openArmPhysicalAnchor b.side a') _ ≤ clearance) ↔ _
    rw [hTag, hAnchor]; rfl
  have hCount : C.originalAnchors.filter (C.anchorNeighbor a') = C.originalAnchors.filter (C.anchorNeighbor a) := by
    ext z₀
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    change (s.physicalFreezeVertexPhase (s.physicalFreezeAnchor a'.1) = s.physicalFreezeVertexPhase z₀ ∧
      torusDistance b.side (openArmPhysicalAnchor b.side a') _ ≤ 50 * r) ↔ _
    rw [hTag, hAnchor]; rfl
  have hFar : C.endpointFar a' p'.2 ↔ C.endpointFar a p.2 := by
    change 6 * r < torusDistance b.side (openArmPhysicalAnchor b.side a') p'.2 ↔ _
    rw [hAnchor]; rfl
  have hVisit (q : s.PhysicalFreezePiece) : C.visits a' q ↔ C.visits a q := by
    change (∃ τ ∈ Icc 0 s.halfTime.val, torusDistance b.side (openArmPhysicalAnchor b.side a') _ < 12 * r) ↔ _
    rw [hAnchor]; rfl
  have hVertex (z₀ : s.PhysicalFreezeVertex) : C.frozenVertexTooClose j.val.1 j.val.2 p' z₀ ↔
      C.frozenVertexTooClose j.val.1 j.val.2 p z₀ := by
    let W := (s.physicalFreezeSampledLayout r u clearance cap visitors).context
      ((attachFreezeRecord s t.root x F z).1, D)
    change W.frozenVertexTooClose j.val.1 j.val.2 p' z₀ ↔ W.frozenVertexTooClose j.val.1 j.val.2 p z₀
    change (((s.physicalFreezeAnchor a'.1 ≠ z₀ ∧ _) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side a') _ ≤ clearance) ∨ _) ↔ _
    rw [hTag, hAnchor]; rfl
  change j.val.1 ∈ Finset.univ → C.ArmPass F D j.val.1 j.val.2 p'
  intro _
  have hInitial : ¬ C.initialArmBad p' := by
    intro hBad
    apply hPass.1
    rcases hBad with h | h | h | h | ⟨z₀,hz₀,h⟩
    · exact (hReg h).elim
    · exact (hConf h).elim
    · exact Or.inr (Or.inr (Or.inl (hFar.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hCount ▸ h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z₀,hz₀,(hClose z₀).mp h⟩)))
  refine ⟨hInitial, ?_⟩
  intro hBad
  apply hPass.2
  let P := openArmFrozenPieceIds ((geom).sampled.layout) F D
  have hP : P.filter (C.visits a') = P.filter (C.visits a) := by
    ext q
    simp only [Finset.mem_filter, hVisit q]
  rcases hBad with h | ⟨q,hq,hv,hr⟩ | ⟨z₀,hz₀,hu⟩
  · exact Or.inl (hP ▸ h)
  · exact Or.inr (Or.inl ⟨q,hq,(hVisit q).mp hv,hr⟩)
  · exact Or.inr (Or.inr ⟨z₀,hz₀,(hVertex z₀).mp hu⟩)

set_option maxHeartbeats 1050000 in
/-- The centered winding with the established bridge quality passes the
actual individual freeze tests throughout the full positive 6r support. -/
theorem openRootAllowed_of_centered_deletionArmGood (z : Z) (j : R) (hNZ : tested j z univ ≠ 0)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hr : 0 ≤ r)
    (hWidth : u ^ (1 / 4 : ℝ) ≤ T)
    (hCoarse : 6 * r * u ^ (1 / 4 : ℝ) ≤ T * (u ^ (1 / 16 : ℝ) / 20))
    (hFine : 6 * r * u ^ (7 / 4 : ℝ) ≤ T * (u ^ (4 / 5 : ℝ) / 2))
    (β : OAI.HardSphere.Bridge.Noise) {period : ℝ} :
    let a := localTorusPositionLift b.side ((pin z j).1 0)
    let a' := deletionTerminalArmEnd b.side a ((pin z j).2 0)
    β ∈ deletionArmGood T period a a' r u (confinementRange v) →
      (s.freezeArmIndex j.val, a, a', β) ∈ allowed z j := by
  intro a a' hGood
  let p : s.FreezeArm := (s.freezeArmIndex j.val, a, a', β)
  obtain ⟨q, hq, hTag, hAnchor⟩ := s.exists_openRootAllowed_fitted t v x y r u clearance cap visitors fill z j hNZ
  have hLift : localTorusPositionProject b.side a = (pin z j).1 0 := localTorusPositionProject_lift b.side _
  have hChord : openArmLiftedNorm (a' - a) ≤ 6 * r := by
    rw [openArmLiftedNorm_terminalChart_sub, hLift]
    exact s.openRootAcceptedPins_dist_le_of_tested_ne_zero t v x y r u clearance cap visitors fill z j hNZ
  have hQuality := (H).physical_quality_of_deletionArmGood (s.freezeArmIndex j.val) a a' β rfl
    (fun J hJ ↦ s.physicalFreezeElementaryInterval_subset J hJ) s.armDuration.property hu hu₁ hr hWidth hChord hCoarse hFine hGood
  exact s.openRootAllowed_of_same_anchor_quality t x y r u clearance cap visitors fill z j q p hq hTag.symm
    (hLift.trans hAnchor.symm) hQuality.1 hQuality.2.1

end
end BoseEinstein.OpenArmWholePeriodStitch
