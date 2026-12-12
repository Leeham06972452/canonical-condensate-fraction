import BoseEinstein.WarmTransportClosedSupportedMean

/-! Unobserved filler paths do not enter the closed physical selection. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
variable (fill fill' : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "R" => RemainingArm F
local notation "G" => fun u ↦ s.physicalFreezeGeometry r reg clearance cap visitors u
local notation "ends" => s.physicalFreezeEnds
local notation "S" => fun u ↦ OpenArmLocalVertexFreezeGeometry.validRecords (G u) Finset.univ F ends u
local notation "allowed" => fun u ↦ OpenArmLocalVertexFreezeGeometry.allowedArms (G u) Finset.univ F ends u
local notation "tested" => fun u ↦ s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors u

set_option maxHeartbeats 700000 in
theorem physicalFreezeValidRecords_fill_eq : S fill = S fill' := by
  ext z
  let d := splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill)
  let d' := splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill')
  let g := G fill
  let C := g.context z.1 d
  let C' := g.context z.1 d'
  have hAgree : ∀ i ∈ F, d i = d' i := splitArmRecord_agrees_frozen F (ends z.1) z.2 _ _
  have hFinal : C.rules.final F d = C'.rules.final F d' := by
    rw [← g.final_eq_context z.1 F d, ← g.final_eq_context z.1 F d']
    exact (g.rules z.1).frozenAt_congr_records hAgree F.card
  have hSep : C.EndsSeparated Finset.univ F d (ends z.1) ↔
      C'.EndsSeparated Finset.univ F d' (ends z.1) := Iff.rfl
  change (C.rules.final F d = F ∧ C.EndsSeparated Finset.univ F d (ends z.1)) ↔
    (C'.rules.final F d' = F ∧ C'.EndsSeparated Finset.univ F d' (ends z.1))
  exact and_congr (congrArg (· = F) hFinal).to_iff hSep

theorem physicalFreezeAllowedArms_fill_eq (z : Z) (j : R) : allowed fill z j = allowed fill' z j := by
  ext a
  let d := splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill)
  let d' := splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill')
  let g := G fill
  let C := g.context z.1 d
  let C' := g.context z.1 d'
  let q := (a, ends z.1 j.val.1 j.val.2)
  change (j.val.1 ∈ Finset.univ → C.ArmPass F d j.val.1 j.val.2 q) ↔
    (j.val.1 ∈ Finset.univ → C'.ArmPass F d' j.val.1 j.val.2 q)
  have hAgree : ∀ i ∈ F, d i = d' i := splitArmRecord_agrees_frozen F (ends z.1) z.2 _ _
  exact imp_congr_right fun _ ↦ g.armPass_iff_of_agree z.1 hAgree j.val.1 j.val.2 q

omit [Fintype s.Exterior] in
theorem physicalFreezeRecordDensity_fill_eq (z : Z) :
    s.physicalFreezeRecordDensity F v fill z = s.physicalFreezeRecordDensity F v fill' z := by
  let p := dropExteriorLifts s F z
  have hFactor (phase : Bool) : s.freezeHalfFactor F phase v (.inl ()) p (fun _ ↦ fill) =
      s.freezeHalfFactor F phase v (.inl ()) p (fun _ ↦ fill') := by
    let H := s.physicalFreezeHalfPieces F phase
    change H.factor subperiodArmInterval v s.halfTime.val (.inl ()) p (fun _ ↦ fill) =
      H.factor subperiodArmInterval v s.halfTime.val (.inl ()) p (fun _ ↦ fill')
    unfold PhysicalPieces.factor
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · exact H.comparison_congr_of_frozen subperiodArmInterval v s.halfTime.val e he p _ _
    · rfl
  unfold physicalFreezeRecordDensity freezeRecordDensity
  rw [hFactor true, hFactor false]

theorem physicalFreezeTestedArmMeasure_fill_eq (z : Z) (j : R) : tested fill z j = tested fill' z j := by
  let f (T : Set s.FreezeArm) := ((s.liftedFreezeArmKernel j.val z.1).restrict T).withDensity
    (fun a ↦ s.physicalFreezeUnaryDensity F v j (z, a))
  change f (allowed fill z j) = f (allowed fill' z j)
  exact congrArg f (s.physicalFreezeAllowedArms_fill_eq F r reg clearance cap visitors fill fill' z j)

theorem physicalFreezeNormalizedArm_fill_eq (z : Z) (j : R) :
    s.physicalFreezeNormalizedArm F v r reg clearance cap visitors fill z j =
      s.physicalFreezeNormalizedArm F v r reg clearance cap visitors fill' z j := by
  let f (μ : Measure s.FreezeArm) := if μ univ = 0 then s.liftedFreezeArmKernel j.val z.1 else (μ univ)⁻¹ • μ
  change f (tested fill z j) = f (tested fill' z j)
  exact congrArg f (s.physicalFreezeTestedArmMeasure_fill_eq F v r reg clearance cap visitors fill fill' z j)

theorem physicalFreezeNormalizedProduct_fill_eq (z : Z) :
    s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill z =
      s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill' z := by
  exact congrArg Measure.pi (funext fun j ↦ s.physicalFreezeNormalizedArm_fill_eq F v r reg clearance cap visitors fill fill' z j)

theorem warmTransportClosedSelectionWeight_fill_eq (q : ℝ) (sel : R → Bool) (z : Z) :
    s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel z =
      s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill' q sel z := by
  have hSel : s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill z q sel =
      s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill' z q sel := by
    unfold physicalFreezeSelectionWeight
    rw [s.physicalFreezeNormalizedProduct_fill_eq F v r reg clearance cap visitors fill fill' z]
  unfold warmTransportClosedSelectionWeight
  change (S fill).indicator _ z * _ * _ = (S fill').indicator _ z * _ * _
  rw [s.physicalFreezeValidRecords_fill_eq F r reg clearance cap visitors fill fill', hSel]
  have hTest : (∏ j : R, tested fill z j univ) = ∏ j : R, tested fill' z j univ :=
    Finset.prod_congr rfl fun j _ ↦ congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (s.physicalFreezeTestedArmMeasure_fill_eq F v r reg clearance cap visitors fill fill' z j)
  change (S fill').indicator _ z * (∏ j : R, tested fill z j univ) * _ =
    (S fill').indicator _ z * (∏ j : R, tested fill' z j univ) * _
  rw [hTest]
  by_cases hz : z ∈ S fill'
  · rw [indicator_of_mem hz, indicator_of_mem hz, s.physicalFreezeRecordDensity_fill_eq F v fill fill' z]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

theorem warmTransportClosedSupportedMean_fill_iff (ε : ℝ) (z : Z) :
    s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε z ↔
      s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill' ε z := by
  unfold WarmTransportClosedSupportedMean
  change (z ∈ S fill → _ → (∏ j : R, tested fill z j univ) ≠ 0 → _) ↔
    (z ∈ S fill' → _ → (∏ j : R, tested fill' z j univ) ≠ 0 → _)
  rw [s.physicalFreezeValidRecords_fill_eq F r reg clearance cap visitors fill fill',
    s.physicalFreezeRecordDensity_fill_eq F v fill fill' z,
    s.physicalFreezeNormalizedProduct_fill_eq F v r reg clearance cap visitors fill fill' z]
  have hTest : (∏ j : R, tested fill z j univ) = ∏ j : R, tested fill' z j univ :=
    Finset.prod_congr rfl fun j _ ↦ congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (s.physicalFreezeTestedArmMeasure_fill_eq F v r reg clearance cap visitors fill fill' z j)
  rw [hTest]

end
end BoseEinstein.OpenArmWholePeriodStitch
