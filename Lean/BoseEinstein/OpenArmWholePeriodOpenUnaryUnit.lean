import BoseEinstein.OpenArmWholePeriodOpenUnaryPieces

/-! Unit physical unary interaction from the true local visitor bath and self comparisons. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw
open private freezePieceOwner from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private wholeInterval_overlap_diag from BoseEinstein.OpenArmWholePeriodMutualMeshClocks

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "h₀" => s.halfTime.val
local notation "T" => s.armDuration.val
local notation "pin" => s.openRootAcceptedPins t x y
local notation "recorded" => openRootRecordedSample s t x y fill
local notation "H" => s.physicalFreezeSampledLayout r u clearance cap visitors
local notation "V" => s.openRootUnaryVisitors t x y r u clearance cap visitors fill

private theorem OpenArmCutComparisonOwner_unary
    {A : Type*} [DecidableEq A] (a b : Option A) (j : A) (h : openArmCutComparisonOwner a b = .inr (.inl j)) :
    (a = some j ∧ b = some j) ∨ (a = some j ∧ b = none) ∨ (a = none ∧ b = some j) := by
  cases a with
  | none => cases b <;> simp_all [openArmCutComparisonOwner]
  | some a =>
    cases b with
    | none => simp_all [openArmCutComparisonOwner]
    | some b =>
      by_cases hab : a = b <;> simp_all [openArmCutComparisonOwner]

set_option maxHeartbeats 1600000 in
/-- Original bounded and hard-sphere unary weights are one when the
actual same-phase comparisons avoid contact. Only visiting frozen
pieces need a moving-versus-frozen separation estimate. -/
theorem openRootFreezeUnaryDensity_eq_one_of_local_clear
    (z : Z) (j : R) (p : s.FreezeArm) (hr : 0 < r) (hRange : confinementRange v ≤ r)
    (hConf : openArmPinnedSamplePath b.side T p.2 ∈
      deletionArmConfined b.side ((pin z j).1 0) (10 * r))
    (hSelf : ∀ c (i l : Fin b.particles), i ≠ l →
      (s.physicalFreezeHalfPieces F c).owner i () = some j →
      (s.physicalFreezeHalfPieces F c).owner l () = some j → ∀ q : Time,
        confinementRange v < torusDistance b.side
          (openArmPinnedSamplePath b.side T p.2 (s.freezeSlotClock (c,i) q) 0)
          (openArmPinnedSamplePath b.side T p.2 (s.freezeSlotClock (c,l) q) 0))
    (hBath : ∀ c (i l : Fin b.particles), i ≠ l →
      (s.physicalFreezeHalfPieces F c).owner i () = some j →
      s.edgeIndex.symm (c,l) ∈ V z j → ∀ q : Time,
        confinementRange v < torusDistance b.side
          (openArmPinnedSamplePath b.side T p.2 (s.freezeSlotClock (c,i) q) 0)
          (localTorusPositionProject b.side (s.openRootUnaryFrozenPath t x y fill z
            (s.edgeIndex.symm (c,l)) q))) :
    s.openRootFreezeUnaryDensity t.root v x F j (z,p) = 1 := by
  let Z₀ := dropExteriorLifts s F (attachFreezeRecord s t.root x F z)
  let Y : R → s.FreezeArm := fun _ ↦ p
  let P (c : Bool) := s.physicalFreezeHalfPieces F c
  let γ := openArmPinnedSamplePath b.side T p.2
  have hLocal (c : Bool) (i l : Fin b.particles) (hil : i ≠ l) (hi : (P c).owner i () = some j)
      (hl : (P c).owner l () = none) (q : Time) :
      confinementRange v < torusDistance b.side ((P c).path i () Z₀ Y q 0)
        ((P c).path l () Z₀ Y q 0) := by
    let f := s.edgeIndex.symm (c,l)
    rw [s.physicalFreezeHalfPieces_path_of_owner F c i j hi,
      s.physicalFreezeHalfPieces_path_of_frozen t x y fill z c l hl]
    change confinementRange v < torusDistance b.side (γ (s.freezeSlotClock (c,i) q) 0)
      (localTorusPositionProject b.side (s.openRootUnaryFrozenPath t x y fill z f q))
    by_cases hf : f ∈ V z j
    · exact hBath c i l hil hi hf q
    · by_contra hHit
      have hDistance := torusDistance_triangle b.side ((pin z j).1 0)
        (γ (s.freezeSlotClock (c,i) q) 0)
        (localTorusPositionProject b.side (s.openRootUnaryFrozenPath t x y fill z f q))
      have hVisit : torusDistance b.side ((pin z j).1 0)
          (localTorusPositionProject b.side (s.openRootUnaryFrozenPath t x y fill z f q)) < 12 * r :=
        by linarith only [hDistance, hConf (s.freezeSlotClock (c,i) q), le_of_not_gt hHit, hRange, hr]
      apply hf
      refine Finset.mem_filter.mpr ⟨?_, q, hVisit⟩
      exact (s.mem_openArmFrozenPieceIds_iff_freezePieceOwner_none t r u clearance cap visitors
        (recorded z).2 f).mpr hl
  have hFactor (c : Bool) : s.freezeHalfFactor F c v (.inr (.inl j)) Z₀ Y = 1 := by
    unfold freezeHalfFactor PhysicalPieces.factor
    apply Finset.prod_eq_one
    intro e _
    split_ifs with he
    · obtain ⟨i,l,⟨⟨⟩,⟨⟩⟩⟩ := e
      let c₀ := subperiodArmInterval i ()
      let c₁ := subperiodArmInterval l.val ()
      let times := c₀.comparisonTimes c₁ h₀
      have hPhase : ∀ᵐ τ ∂times.phase, ∃ n, τ ∈ times.overlap n :=
        (c₀.phase_ae_overlap_zero c₁ h₀).mono (fun _ hτ ↦ ⟨0,hτ⟩)
      let paths := ((P c).path i () Z₀ Y, (P c).path l.val () Z₀ Y)
      have hAvoid : paths ∉ openArmCanonicalContact b.side times.overlap (confinementRange v) := by
        rintro ⟨n, ⟨q, q'⟩, hEq, hNear⟩
        have heq : q = q' := wholeInterval_overlap_diag h₀ n (q,q') hEq
        subst q'
        unfold PhysicalPieces.comparisonOwner at he
        let _ : DecidableEq s.Active := Classical.decEq _
        have hOwners := OpenArmCutComparisonOwner_unary _ _ j he
        have hSep : confinementRange v < torusDistance b.side (paths.1 q 0) (paths.2 q 0) := by
          rcases hOwners with ⟨hi,hl⟩ | ⟨hi,hl⟩ | ⟨hi,hl⟩
          · change confinementRange v < torusDistance b.side ((P c).path i () Z₀ Y q 0)
              ((P c).path l.val () Z₀ Y q 0)
            rw [s.physicalFreezeHalfPieces_path_of_owner F c i j hi,
              s.physicalFreezeHalfPieces_path_of_owner F c l.val j hl]
            exact hSelf c i l.val l.property.ne hi hl q
          · exact hLocal c i l.val l.property.ne hi hl q
          · change confinementRange v < torusDistance b.side ((P c).path i () Z₀ Y q 0)
              ((P c).path l.val () Z₀ Y q 0)
            rw [torusDistance_comm]
            exact hLocal c l.val i l.property.ne.symm hl hi q
        exact (not_le.mpr hSep) hNear
      have hZero := openArmCanonicalPairDeficit_eq_zero_of_notMem_contact b.side v times hPhase paths hAvoid
      have hOne := (sub_eq_zero.mp hZero).symm
      change ENNReal.ofReal (openArmCanonicalPairWeight b.side v times.overlap times.phase paths) = 1
      rw [hOne, ENNReal.ofReal_one]
    · rfl
  change s.freezeHalfFactor F true v (.inr (.inl j)) Z₀ Y *
    s.freezeHalfFactor F false v (.inr (.inl j)) Z₀ Y = _
  rw [hFactor true, hFactor false, one_mul]

end
end BoseEinstein.OpenArmWholePeriodStitch
