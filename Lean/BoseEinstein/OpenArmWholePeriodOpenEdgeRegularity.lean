import BoseEinstein.OpenArmWholePeriodOpenEdgeMesh
import BoseEinstein.WholePeriodArmQualityFromFreeze

/-! Regularity and pin support of the actual crossed tested trajectories. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private readPath measurable_readPath from BoseEinstein.OpenArmWholePeriodOpenEdgeMean

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "Path" => ConfigurationPath 1 b.side
local notation "L" => b.side
local notation "duration" => s.armDuration.val

/-- Projected modulus on one specified physical arm interval. -/
def normalizedPieceOscillation (J : Set ℝ) (step displacement : ℝ) (γ : Path) : Prop :=
  ∀ x y : Time, duration * (x : ℝ) ∈ J → duration * (y : ℝ) ∈ J →
    duration * |(x : ℝ) - (y : ℝ)| ≤ step → torusDistance L (γ x 0) (γ y 0) ≤ displacement

set_option maxHeartbeats 850000 in
private theorem isClosed_normalizedPieceOscillation (J : Set ℝ) (step displacement : ℝ) :
    IsClosed {γ : Path | s.normalizedPieceOscillation J step displacement γ} := by
  let Q := {p : Time × Time // duration * (p.1 : ℝ) ∈ J ∧ duration * (p.2 : ℝ) ∈ J ∧
    duration * |(p.1 : ℝ) - (p.2 : ℝ)| ≤ step}
  let S (p : Q) : Set Path := {γ | torusDistance L (γ p.val.1 0) (γ p.val.2 0) ≤ displacement}
  have hS (p : Q) : IsClosed (S p) := by
    have hEval (x : Time) : Continuous (fun γ : Path ↦ γ x 0) :=
      (continuous_apply 0 : Continuous (fun X : Configuration ⟨1, L⟩ ↦ X 0)).comp (continuous_eval_const x)
    have hCoord (x : Time) (l : Fin 3) : Continuous (fun γ : Path ↦ γ x 0 l) :=
      (continuous_apply l : Continuous (fun X : Torus L ↦ X l)).comp (hEval x)
    have hD : Continuous (fun γ : Path ↦ torusDistance L (γ p.val.1 0) (γ p.val.2 0)) := by
      unfold torusDistance
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun l _ ↦
        ((hCoord p.val.1 l).dist (hCoord p.val.2 l)).pow 2)
    exact isClosed_le hD continuous_const
  have hEq : {γ : Path | s.normalizedPieceOscillation J step displacement γ} = ⋂ p : Q, S p := by
    ext γ
    rw [mem_iInter]
    change s.normalizedPieceOscillation J step displacement γ ↔
      ∀ p : Q, torusDistance L (γ p.val.1 0) (γ p.val.2 0) ≤ displacement
    exact ⟨fun h p ↦ h p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2,
      fun h x y hx hy hxy ↦ h ⟨(x,y), hx, hy, hxy⟩⟩
  rw [hEq]
  exact isClosed_iInter hS

/-- Both dilute-scale moduli on each true half-period interval, together
with the exact projected pins of the full lifted trajectory. -/
def wholePeriodPinnedRegularPath (u : ℝ) (pin : LabelledEndpoints ⟨1, L⟩) : Set Path :=
  {γ | (γ 0, γ 1) = pin ∧ ∀ J ∈ s.physicalFreezeElementaryIntervals,
    s.normalizedPieceOscillation J (u ^ (1 / 4 : ℝ)) (u ^ (1 / 16 : ℝ) / 10) γ ∧
    s.normalizedPieceOscillation J (u ^ (7 / 4 : ℝ)) (u ^ (4 / 5 : ℝ)) γ}

theorem measurableSet_wholePeriodPinnedRegularPath (u : ℝ) (pin : LabelledEndpoints ⟨1, L⟩) :
    MeasurableSet (s.wholePeriodPinnedRegularPath u pin) := by
  have hPin : IsClosed {γ : Path | (γ 0, γ 1) = pin} :=
    isClosed_eq ((continuous_eval_const (0 : Time)).prodMk (continuous_eval_const (1 : Time))) continuous_const
  have hEq : s.wholePeriodPinnedRegularPath u pin = {γ : Path | (γ 0, γ 1) = pin} ∩
      ⋂ J ∈ s.physicalFreezeElementaryIntervals, ({γ : Path |
        s.normalizedPieceOscillation J (u ^ (1 / 4 : ℝ)) (u ^ (1 / 16 : ℝ) / 10) γ} ∩
        {γ : Path | s.normalizedPieceOscillation J (u ^ (7 / 4 : ℝ)) (u ^ (4 / 5 : ℝ)) γ}) := by
    ext γ
    simp only [wholePeriodPinnedRegularPath, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hEq]
  exact (hPin.inter (isClosed_iInter fun J ↦ isClosed_iInter fun _ ↦
    (s.isClosed_normalizedPieceOscillation J _ _).inter (s.isClosed_normalizedPieceOscillation J _ _))).measurableSet

variable (t : s.FreeRootTag) [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "projected" => s.openRootNormalizedPath t v x y r u clearance cap visitors fill
local notation "geom" => s.openRootPhysicalFreezeGeometry t.root x r u clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y

set_option maxHeartbeats 1000000 in
/-- Every actually accepted lifted arm obeys the claimed projected modulus
on the original physical intervals. -/
theorem wholePeriodNormalizedPieceOscillation_of_openRootAllowed
    (z : Z) (j : R) (a : s.FreezeArm)
    (hAllowed : a ∈ (geom).allowedArms Finset.univ F ends fill z j)
    (J : Set ℝ) (hJ : J ∈ s.physicalFreezeElementaryIntervals) :
    s.normalizedPieceOscillation J (u ^ (1 / 4 : ℝ)) (u ^ (1 / 16 : ℝ) / 10) (readPath s a) ∧
    s.normalizedPieceOscillation J (u ^ (7 / 4 : ℝ)) (u ^ (4 / 5 : ℝ)) (readPath s a) := by
  let C := (geom).recordedContext z.1 F (ends z.1) fill z.2
  have hInitial : ¬ C.initialArmBad (a, ends z.1 j.val.1 j.val.2) := (hAllowed (Finset.mem_univ _)).1
  have hir : ¬ C.armIrregular a := fun h ↦ hInitial (Or.inl h)
  have hReg : MarkedSegment.RegularPiece u
      (fun τ ↦ (WithLp.toLp 2 (openArmPinnedEval duration (openArmElapsedClock duration) a.2 τ) : Position)) J := by
    change ¬ ¬ ∀ J ∈ s.physicalFreezeElementaryIntervals, MarkedSegment.RegularPiece u
      (fun τ ↦ (WithLp.toLp 2 (openArmPinnedEval duration (openArmElapsedClock duration) a.2 τ) : Position)) J at hir
    exact not_not.mp hir J hJ
  have hClock (q : Time) : openArmElapsedClock duration (duration * (q : ℝ)) = q := by
    have hPos := s.armDuration.property
    have hMem : duration * (q : ℝ) ∈ Icc 0 duration :=
      ⟨mul_nonneg hPos.le q.property.1, mul_le_of_le_one_right hPos.le q.property.2⟩
    apply Subtype.ext
    rw [openArmElapsedClock_val hPos hMem, mul_comm, mul_div_cancel_right₀ _ hPos.ne']
  have convertOscillation (step displacement : ℝ) (hTest : MarkedSegment.PieceOscillation
      (fun τ ↦ (WithLp.toLp 2 (openArmPinnedEval duration (openArmElapsedClock duration) a.2 τ) : Position))
      J step displacement) : s.normalizedPieceOscillation J step displacement (readPath s a) := by
    intro p q hp hq hTime
    have hTime' : |duration * (p : ℝ) - duration * (q : ℝ)| ≤ step := by
      rwa [← mul_sub, abs_mul, abs_of_pos s.armDuration.property]
    have hTest' := hTest _ hp _ hq hTime'
    simp only [openArmPinnedEval, hClock, dist_eq_norm] at hTest'
    unfold readPath
    rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply]
    let path := OAI.HardSphere.Bridge.leg duration a.2.1 a.2.2.1 a.2.2.2
    exact (torusDistance_project_le_openArmLiftedNorm L _ _).trans (by
      change ‖(WithLp.toLp 2 (path q) : Position) - WithLp.toLp 2 (path p)‖ ≤ displacement
      rw [norm_sub_rev]
      exact hTest')
  exact ⟨convertOscillation _ _ hReg.1, convertOscillation _ _ hReg.2⟩

/-- Half-mass actual crossed arm paths satisfy both original regularity
tests together with the true split-root pins almost surely. -/
theorem openRootNormalizedPath_regular_ae (z : Z) (j : R) (hHalf : (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ) :
    ∀ᵐ γ ∂projected z j, γ ∈ s.wholePeriodPinnedRegularPath u (s.openRootAcceptedPins t x y z j) := by
  let pin := s.openRootAcceptedPins t x y z j
  have hNZ : tested j z univ ≠ 0 := ((show 0 < (2 : ℝ≥0∞)⁻¹ by norm_num).trans_le hHalf).ne'
  have hPin : ∀ᵐ γ ∂projected z j, (γ 0, γ 1) = pin :=
    (Measure.absolutelyContinuous_of_le (s.openRootNormalizedPath_le_two_smul t v x y r u clearance cap visitors fill z j hHalf)).ae_le
      (Measure.ae_smul_measure (freePinnedPathLaw_endpoints_ae ⟨1, L⟩ duration pin) _)
  have hMeas : MeasurableSet {γ : Path | (γ 0, γ 1) = pin} :=
    (isClosed_eq ((continuous_eval_const (0 : Time)).prodMk (continuous_eval_const (1 : Time))) continuous_const).measurableSet
  have hPin' := (ae_map_iff (measurable_readPath s).aemeasurable hMeas).mp hPin
  apply (ae_map_iff (measurable_readPath s).aemeasurable (s.measurableSet_wholePeriodPinnedRegularPath u pin)).mpr
  filter_upwards [s.openRootNormalizedArm_allowed_ae t v x y r u clearance cap visitors fill z j hNZ, hPin'] with a ha hp
  exact ⟨hp, fun J hJ ↦ s.wholePeriodNormalizedPieceOscillation_of_openRootAllowed t x y r u clearance cap visitors fill
    z j a ha.1 J hJ⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
