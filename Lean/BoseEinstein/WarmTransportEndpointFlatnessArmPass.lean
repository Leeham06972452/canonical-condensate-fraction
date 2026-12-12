import BoseEinstein.WholePeriodArmQualityFromFreeze
import BoseEinstein.OpenArmWholePeriodOpenUnaryQuality
import BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile
import BoseEinstein.WarmTransportEndpointKernel

/-! Static freeze tests after changing the terminal endpoint of a retained arm. -/

namespace BoseEinstein.OpenArmPhysicalFreezeLayout

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking

open scoped Classical

open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

noncomputable section

variable {I B P V : Type*} {L : SideLength} (H : OpenArmPhysicalFreezeLayout I B P V L)

/-- At a fixed physical anchor and tag, the original successful static tests
can be reused. A new path needs its own regularity, confinement and reach,
and its endpoint must avoid the frozen vertices in its phase. -/
theorem warmArmPass_of_same_anchor
    [DecidableEq I] [DecidableEq P] [DecidableEq V]
    (F : Finset I) (d : I → OpenArmFreezeRecord (OpenArmPhysicalArm B) (Torus L))
    (i : I) (side : Fin 2) (old current : OpenArmPhysicalArm B × Torus L)
    (hOld : H.context.ArmPass F d i side old)
    (hTag : current.1.1 = old.1.1)
    (hAnchor : openArmPhysicalAnchor L current.1 = openArmPhysicalAnchor L old.1)
    (hReg : ¬ H.context.armIrregular current.1)
    (hConfined : ¬ H.context.armUnconfined current.1)
    (hReach : ¬ H.context.endpointFar current.1 current.2)
    (hClear : ∀ w ∈ frozenCollection H.context.exteriorVertices H.context.armVertices d F,
      H.markId i side ≠ w → H.markPhase = H.vertexPhase w →
      H.clearance < torusDistance L current.2 (H.vertexPosition w)) :
    H.context.ArmPass F d i side current := by
  have hNeighbor (w : V) : H.context.anchorNeighbor current.1 w = H.context.anchorNeighbor old.1 w := by
    simp only [context, hTag, hAnchor]
  have hAnchorClose (w : V) : H.context.anchorTooClose current.1 w ↔ H.context.anchorTooClose old.1 w := by
    simp only [context, hTag, hAnchor]
  have hVisit (p : P) : H.context.visits current.1 p = H.context.visits old.1 p := by
    simp only [context, hAnchor]
  constructor
  · intro hBad
    unfold initialArmBad at hBad
    rcases hBad with h | h | h | h | ⟨w, hw, h⟩
    · exact hReg h
    · exact hConfined h
    · exact hReach h
    · exact hOld.1 (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [hNeighbor] using h)))))
    · exact hOld.1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hw, (hAnchorClose w).mp h⟩))))
  · intro hBad
    unfold laterArmBad at hBad
    rcases hBad with h | ⟨p, hp, hV, hI⟩ | ⟨w, hw, hNear⟩
    · exact hOld.2 (Or.inl (by simpa only [hVisit] using h))
    · exact hOld.2 (Or.inr (Or.inl ⟨p, hp, by simpa only [hVisit] using hV, hI⟩))
    · change
        ((H.anchorId current.1.1 ≠ w ∧ H.vertexPhase (H.anchorId current.1.1) = H.vertexPhase w) ∧
          torusDistance L (openArmPhysicalAnchor L current.1) (H.vertexPosition w) ≤ H.clearance) ∨
        ((H.markId i side ≠ w ∧ H.markPhase = H.vertexPhase w) ∧
          torusDistance L current.2 (H.vertexPosition w) ≤ H.clearance) at hNear
      rcases hNear with hAnchorNear | ⟨⟨hID, hPhase⟩, hClose⟩
      · apply hOld.2
        refine Or.inr (Or.inr ⟨w, hw, ?_⟩)
        exact Or.inl (by simpa only [hTag, hAnchor] using hAnchorNear)
      · exact (hClear w hw hID hPhase).not_ge hClose

end
end BoseEinstein.OpenArmPhysicalFreezeLayout

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped Classical

open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests
open private openRootRecordedSample openRootInitialArmBad_congr openRootLaterArmBad_congr
  from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private physicalFreezeElementaryInterval_subset from BoseEinstein.OpenArmWholePeriodOpenUnaryQuality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "L" => b.side
local notation "sampling" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "observed" => fun z ↦ openRootRecordedSample s t 0 0 fill z
local notation "rootArm" => fun d : Fin 2 ↦ (Subtype.mk (t.root, d) t.root_unfrozen : RemainingArm F)
local notation "ends" => fun x ↦ s.openRootPhysicalFreezeEnds t.root x x
local notation "geom" => fun x ↦ s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill
local notation "allowed" => fun x z d ↦ OpenArmLocalVertexFreezeGeometry.allowedArms
  (geom x) Finset.univ F (ends x) fill z (rootArm d)

/-- The frozen center and visitor tests read the record with the deleted
mark set to a placeholder. Its position is supplied separately to the arm test. -/
def warmTerminalFrozenLayout (z : Z) :
    OpenArmPhysicalFreezeLayout s.Active s.Arm s.PhysicalFreezePiece s.PhysicalFreezeVertex L :=
  { (sampling).layout with
    vertexPosition := (sampling).vertex (observed z)
    piecePath := fun p u ↦ (sampling).path (observed z) p ((sampling).pieceClock p u) }

local notation "H" => s.warmTerminalFrozenLayout t r reg clearance cap visitors fill

/-- Exactly the frozen vertex IDs that constrain the proposed phase-zero pin. -/
def warmTerminalFrozenEndpointVertices (z : Z) (d : Fin 2) : Finset s.PhysicalFreezeVertex :=
  (openArmFrozenVertexIds (H z) F (observed z).2).filter
    (fun w ↦ (H z).markId t.root d ≠ w ∧ (H z).markPhase = (H z).vertexPhase w)

local notation "vertices" => s.warmTerminalFrozenEndpointVertices t r reg clearance cap visitors fill

/-- The additional root clearance needed for the individual tested arm. -/
def warmTerminalFrozenEndpointAllowed (z : Z) (d : Fin 2) : Set (Torus L) :=
  deletionRetainedFixedAllowed L (vertices z d) (H z).vertexPosition clearance

theorem measurableSet_warmTerminalFrozenEndpointAllowed (z : Z) (d : Fin 2) :
    MeasurableSet (s.warmTerminalFrozenEndpointAllowed t r reg clearance cap visitors fill z d) :=
  measurableSet_deletionRetainedFixedAllowed L _ _ _

set_option maxHeartbeats 850000 in
theorem mem_openRootAllowedArms_diagonal_iff_warmTerminalArmPass
    (z : Z) (d : Fin 2) (x : Torus L) (a : s.FreezeArm) :
    a ∈ allowed x z d ↔ (H z).context.ArmPass F (observed z).2 t.root d (a, x) := by
  let w := openRootRecordedSample s t x x fill z
  change (t.root ∈ Finset.univ → ((sampling).context w).ArmPass F w.2 t.root d
    (a, ends x z.1 t.root d)) ↔ _
  have hx : ends x z.1 t.root d = x := by simp only [openRootPhysicalFreezeEnds, ite_self, ite_true]
  rw [hx]
  simp only [Finset.mem_univ, true_implies]
  exact and_congr (not_congr (openRootInitialArmBad_congr s t x x 0 0 r reg clearance cap visitors fill z (a, x)))
    (not_congr (openRootLaterArmBad_congr s t x x 0 0 r reg clearance cap visitors fill z F
      (fun _ h ↦ h) t.root d (a, x)))

set_option maxHeartbeats 1000000 in
/-- A centered lift at a newly permitted endpoint passes the actual
crossed root tests when an old lift at that anchor already passed them. -/
theorem warmTerminalCenteredSample_mem_allowed
    (z : Z) (d : Fin 2) (ξ x : Torus L) (old : s.FreezeArm)
    (hOld : old ∈ allowed ξ z d) (hTag : old.1 = s.freezeArmIndex (t.root, d))
    (hAnchor : openArmPhysicalAnchor L old = s.rootRecordAnchor t d z)
    (hu : 0 < reg) (hu₁ : reg ≤ 1) (hr : 0 ≤ r) (hWidth : reg ^ (1 / 4 : ℝ) ≤ s.armDuration.val)
    (hCoarse : 6 * r * reg ^ (1 / 4 : ℝ) ≤ s.armDuration.val * (reg ^ (1 / 16 : ℝ) / 20))
    (hFine : 6 * r * reg ^ (7 / 4 : ℝ) ≤ s.armDuration.val * (reg ^ (4 / 5 : ℝ) / 2))
    (hNear : torusDistance L (s.rootRecordAnchor t d z) x ≤ 6 * r)
    (hClear : x ∈ s.warmTerminalFrozenEndpointAllowed t r reg clearance cap visitors fill z d)
    (period radius : ℝ) (β : Noise) :
    let a := localTorusPositionLift L (s.rootRecordAnchor t d z)
    let y := deletionTerminalArmEnd L a x
    β ∈ deletionArmGood s.armDuration.val period a y r reg radius →
    (s.freezeArmIndex (t.root, d), a, y, β) ∈ allowed x z d := by
  intro a y hGood
  let p : s.FreezeArm := (s.freezeArmIndex (t.root, d), a, y, β)
  have ha : localTorusPositionProject L a = s.rootRecordAnchor t d z := localTorusPositionProject_lift L _
  have hChord : openArmLiftedNorm (y - a) ≤ 6 * r := by
    rw [openArmLiftedNorm_terminalChart_sub, ha]
    exact hNear
  have hQuality := (H z).physical_quality_of_deletionArmGood (s.freezeArmIndex (t.root, d)) a y β rfl
    (fun J hJ ↦ physicalFreezeElementaryInterval_subset s J hJ) s.armDuration.property
    hu hu₁ hr hWidth hChord hCoarse hFine hGood
  apply (s.mem_openRootAllowedArms_diagonal_iff_warmTerminalArmPass t r reg clearance cap visitors fill z d x p).mpr
  have hOld' := (s.mem_openRootAllowedArms_diagonal_iff_warmTerminalArmPass t r reg clearance cap visitors fill z d ξ old).mp hOld
  have hA : openArmPhysicalAnchor L p = openArmPhysicalAnchor L old := ha.trans hAnchor.symm
  have hReach : ¬ (H z).context.endpointFar p x := by
    change ¬ 6 * r < torusDistance L (localTorusPositionProject L a) x
    rw [ha]
    exact not_lt_of_ge hNear
  have hClear' (w : s.PhysicalFreezeVertex) (hw : w ∈ frozenCollection (H z).context.exteriorVertices
      (H z).context.armVertices (observed z).2 F) (hID : (H z).markId t.root d ≠ w)
      (hPhase : (H z).markPhase = (H z).vertexPhase w) :
      clearance < torusDistance L x ((H z).vertexPosition w) := by
    have hv : w ∈ vertices z d := Finset.mem_filter.mpr ⟨hw, hID, hPhase⟩
    apply lt_of_not_ge
    intro h
    apply hClear
    refine mem_iUnion₂.mpr ⟨w, hv, ?_⟩
    change torusDistance L ((H z).vertexPosition w) x ≤ clearance
    rwa [torusDistance_comm]
  exact (H z).warmArmPass_of_same_anchor F (observed z).2 t.root d (old, ξ) (p, x) hOld'
    hTag.symm hA hQuality.1 hQuality.2.1 hReach hClear'

variable (v : Interaction)

set_option maxHeartbeats 900000 in
/-- A nonzero actual root kernel at one endpoint provides the fitted
old path needed for moving this arm within its permitted cube. -/
theorem exists_warmTerminalAllowed_fitted (z : Z) (d : Fin 2) (ξ : Torus L)
    (hPos : s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d ξ ≠ 0) :
    ∃ a ∈ allowed ξ z d, a.1 = s.freezeArmIndex (t.root, d) ∧
      openArmPhysicalAnchor L a = s.rootRecordAnchor t d z := by
  let j := rootArm d
  have hMass : s.openRootTestedArmKernel t.root v ξ ξ r reg clearance cap visitors F fill j z univ ≠ 0 := by
    intro h
    exact hPos (by rw [warmTransportRootArmKernel, show
      s.openRootTestedArmKernel t.root v ξ ξ r reg clearance cap visitors F fill (rootArm d) z univ = 0 from h,
      mul_zero])
  obtain ⟨a, ha, hTag, hAnchor⟩ := s.exists_openRootAllowed_fitted t v ξ ξ r reg clearance cap visitors fill z j hMass
  have hPin : (s.openRootAcceptedPins t ξ ξ z j).1 0 = s.rootRecordAnchor t d z := by
    change (s.freezePins (s.freezeArmIndex j.val) ((s.splitRootExposed t.root).symm
      ((if (s.freezeArmIndex j.val).2 then ξ else ξ), z.1.1))).1 0 = _
    rw [ite_self, s.freezePins_insertRootExposed]
    unfold rootRecordAnchor observedFreezeAnchor
    rw [s.freezePins_insertRootExposed]
  exact ⟨a, ha, hTag, hAnchor.trans hPin⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
