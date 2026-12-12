import BoseEinstein.OpenArmWholePeriodOpenTaggedRemainder

/-! The exact diagonal of the whole-period reopened tagged root. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere MarkedSegment
open scoped ENNReal Classical

open private attachFreezeRecord insertOpenRootExterior openRootFreezeRecordInteraction
  from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootSurvivorWeight from BoseEinstein.OpenArmWholePeriodOpenRootCutoff

noncomputable section

set_option maxHeartbeats 1000000

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (x : Torus b.side)

local notation "Split" => s.splitRootFreezeSample t.frozen t.root t.root_unfrozen
local notation "Open" => s.OpenRootFreezeBranch t.root t.frozen
local notation "Closed" => s.PhysicalFreezeBranchSample t.frozen
local notation "Bath" => s.RootRemovedFreezeSample t.frozen t.root

/-- Attach the common closed position to a diagonally reopened sample. -/
def closeOpenTaggedSample (q : Open) : Closed :=
  (attachFreezeRecord s t.root x t.frozen q.1, q.2)

theorem closeOpenTaggedSample_split (p : Bath) (a : Fin 2 → s.FreezeArm) :
    s.closeOpenTaggedSample t x ((s.splitOpenRootSurvivors t).symm (p, a)) = (Split).symm (p, (x, a)) := rfl

theorem openRootPhysicalFreezeEnds_diag (z : s.RootRemovedExterior t.root) :
    s.openRootPhysicalFreezeEnds t.root x x z =
      s.physicalFreezeEnds (insertOpenRootExterior s t.root x z) := by
  funext i d
  by_cases hi : i = t.root
  · subst i
    change (if t.root = t.root then (if d = 0 then x else x) else _) =
      (s.freezePins (s.freezeArmIndex (t.root, d)) ((s.splitRootExposed t.root).symm (x, z.1))).2 0
    rw [ite_eq_left (rfl : t.root = t.root), ite_self, s.freezePins_insertRootExposed]
    simp [freezeArmIndex]
  · exact ite_eq_right hi

variable [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "GO" => s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill
local notation "GC" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "EO" => s.openRootPhysicalFreezeEnds t.root x x
local notation "EC" => s.physicalFreezeEnds

omit [DiscreteMeasurableSpace s.Arm] in
private theorem openRootRecordedContext_diag (q : Open) :
    (GO).recordedContext q.1.1 t.frozen (EO q.1.1) fill q.1.2 =
      (GC).recordedContext (s.closeOpenTaggedSample t x q).1.1 t.frozen
        (EC (s.closeOpenTaggedSample t x q).1.1) fill q.1.2 := by
  rw [s.openRootPhysicalFreezeEnds_diag t x q.1.1]
  rfl

omit [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
private theorem openRootFreezeRecordDensity_diag (q : Open) :
    s.openRootFreezeRecordDensity t.root v x x t.frozen fill q.1 =
      s.physicalFreezeRecordDensity t.frozen v fill (s.closeOpenTaggedSample t x q).1 := by
  unfold openRootFreezeRecordDensity openRootFreezeRecordInteraction physicalFreezeRecordDensity freezeRecordDensity
  congr 1
  simp only [openRootStitchedHeat, armHeat, openRootArmPins, ite_self]
  rfl

omit [DiscreteMeasurableSpace s.Arm] in
private theorem openRootFreezeAllowed_diag (q : Open) (j : RemainingArm t.frozen) :
    (GO).allowedArms Finset.univ t.frozen EO fill q.1 j =
      (GC).allowedArms Finset.univ t.frozen EC fill (s.closeOpenTaggedSample t x q).1 j := by
  unfold OpenArmLocalVertexFreezeGeometry.allowedArms
  rw [s.openRootRecordedContext_diag t x r reg clearance cap visitors fill q,
    s.openRootPhysicalFreezeEnds_diag t x q.1.1]
  rfl

omit [DiscreteMeasurableSpace s.Arm] in
/-- Every cutoff, freezing and unary weight on the diagonal agrees with
the actual closed branch evaluated at the attached position. -/
theorem openRootTaggedBranchWeight_diag (q : Open) :
    s.openRootTaggedBranchWeight t x x v r reg clearance cap visitors fill q =
      s.freezeBranchCutoffWeight t v r reg clearance cap visitors fill (s.closeOpenTaggedSample t x q) := by
  have hValid : q.1 ∈ (GO).validRecords Finset.univ t.frozen EO fill ↔
      (s.closeOpenTaggedSample t x q).1 ∈ (GC).validRecords Finset.univ t.frozen EC fill := by
    simp only [OpenArmLocalVertexFreezeGeometry.validRecords, mem_ofPred_eq]
    rw [s.openRootRecordedContext_diag t x r reg clearance cap visitors fill q,
      s.openRootPhysicalFreezeEnds_diag t x q.1.1]
    rfl
  have hAllow := funext (s.openRootFreezeAllowed_diag t x r reg clearance cap visitors fill q)
  unfold openRootTaggedBranchWeight freezeBranchCutoffWeight openRootSurvivorWeight
  rw [hAllow]
  simp only [Set.indicator, ← hValid, s.openRootFreezeRecordDensity_diag t x v fill q]
  rfl

omit [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
theorem reopenedRootArmKernel_diag (p : Bath) :
    s.reopenedRootArmKernel t x x p = s.deletedRootArmKernel t (p.1, x) := by
  rw [reopenedRootArmKernel, deletedRootArmKernel, Kernel.comap_apply, Kernel.comap_apply]
  change Measure.pi _ = Measure.pi _
  congr 1
  funext d
  change s.liftedFreezeArmKernel (t.root, d)
    ((s.splitRootLiftedExterior t.root).symm (p.1.1, if (s.freezeArmIndex (t.root, d)).2 then x else x)) = _
  rw [ite_self]
  rfl

omit [DiscreteMeasurableSpace s.Arm] in
/-- Closed deletion is the integral over the physical cell of its
exact reopened diagonal density, retaining an arbitrary branch test. -/
theorem deletedRootWeight_eq_lintegral_openDiagonal (Q : Set (Torus b.side)) (W : Closed → ℝ≥0∞) (p : Bath) :
    s.deletedRootWeight t Q (s.freezeBranchCutoffWeight t v r reg clearance cap visitors fill * W) p =
      ∫⁻ ξ in Q, s.reopenedRootWeight t ξ ξ
        (s.openRootTaggedBranchWeight t ξ ξ v r reg clearance cap visitors fill *
          (W ∘ s.closeOpenTaggedSample t ξ)) p := by
  unfold deletedRootWeight reopenedRootWeight
  apply lintegral_congr
  intro ξ
  rw [s.reopenedRootArmKernel_diag t ξ p]
  apply lintegral_congr
  intro a
  change _ = s.openRootTaggedBranchWeight t ξ ξ v r reg clearance cap visitors fill
    ((s.splitOpenRootSurvivors t).symm (p, a)) * W (s.closeOpenTaggedSample t ξ ((s.splitOpenRootSurvivors t).symm (p, a)))
  rw [s.openRootTaggedBranchWeight_diag t ξ v r reg clearance cap visitors fill,
    s.closeOpenTaggedSample_split t ξ p a]
  rfl

variable [Fintype s.Exposed]

/-- The actual closed cutoff branch on a terminal region projects as
the region integral of the reopened diagonal on the common prior. -/
theorem map_restrict_physicalFreezeBranchLaw_eq_openDiagonal (hRange : confinementRange v ≤ r)
    (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) {W : Closed → ℝ≥0∞} (hW : Measurable W) :
    ((((s.physicalFreezeBranchLaw v r reg clearance cap visitors t.frozen fill).withDensity W).restrict
      {p | p.1.1.1 (s.rootExposedVertex t.root) ∈ Q}).map (s.eraseFreeRoot t)) =
    ((s.taggedDeletionReference t).withDensity (fun p ↦ ∫⁻ ξ in Q, s.reopenedRootWeight t ξ ξ
      (s.openRootTaggedBranchWeight t ξ ξ v r reg clearance cap visitors fill *
        (W ∘ s.closeOpenTaggedSample t ξ)) p)).map
        (fun p : Bath ↦ (⟨t, p⟩ : s.TaggedRootRemainder)) := by
  rw [s.map_restrict_physicalFreezeBranchLaw_eraseFreeRoot t v r reg clearance cap visitors fill hRange Q hQ hW,
    funext (s.deletedRootWeight_eq_lintegral_openDiagonal t v r reg clearance cap visitors fill Q W)]

end
end BoseEinstein.OpenArmWholePeriodStitch
