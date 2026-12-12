import BoseEinstein.WarmTransportMovingReference
import BoseEinstein.WarmTransportProfileBound
import BoseEinstein.DeletionTransportExteriorConditional

/-! Exact disintegration of a measured warm branch over its moving positions. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (hRoot : t.root ∉ G)

local notation "X" => Torus b.side
local notation "A" => (s.WarmTransportFixedExposed t G hRoot → X)
local notation "B" => (s.WarmTransportMovingExposed t G hRoot → X)
local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "Fixed" => (A × s.ExteriorLiftArray) × (FrozenArm F → s.FreezeArm)
local notation "split" => s.warmTransportSplitFreezeRecord t G hRoot

variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "branch" => fun ξ q ↦ s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection

/-- The exact weight of a positive branch on the split physical record. -/
def warmTransportMovingBranchWeight (ξ : X) (q : ℝ) (p : Fixed × B) : ℝ :=
  (branch ξ q ((split).symm p)).toReal

local notation "weight" => s.warmTransportMovingBranchWeight t G hRoot v r reg clearance cap visitors fill

theorem measurable_warmTransportMovingBranchWeight (ξ : X) (q : ℝ) : Measurable (weight ξ q) :=
  ((s.measurable_openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection).comp
    (split).symm.measurable).ennreal_toReal

variable [Fintype s.Exposed]

local notation "ν" => s.rootRemovedFreezeRecordMeasure F t.root
local notation "νFixed" => s.warmTransportFixedFreezeRecordMeasure t G hRoot
local notation "μMoving" => (Measure.pi fun _ : s.WarmTransportMovingExposed t G hRoot ↦ (volume : Measure X))

theorem integrable_warmTransportMovingBranchWeight (ξ : X) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    Integrable (weight ξ q) ((νFixed).prod μMoving) := by
  obtain ⟨C, hC, hBound⟩ := s.exists_warm_openRootPositiveBranchWeight_bound t v r reg clearance cap visitors fill hq hq₁
  apply (integrable_const C.toReal).mono' (s.measurable_warmTransportMovingBranchWeight t G hRoot v r reg clearance
    cap visitors fill ξ q).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm ▸
    ENNReal.toReal_mono hC (hBound ξ ξ ((split).symm p))

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The selected warm branch, normalized before splitting, disintegrates
as its exact fixed-record marginal and the normalized moving section. -/
theorem map_normalized_warmTransportMovingBranch (hFrozen : Disjoint G F) (ξ : X)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    let w := weight ξ q
    let f (z : Z) := (branch ξ q z).toReal
    ((ν).withDensity (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity ν f z))).map split =
      deletionExteriorMeasure νFixed μMoving w ⊗ₘ deletionExteriorConditional μMoving w := by
  intro w f
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite νFixed := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite μMoving := IsFiniteMeasure.toSigmaFinite _
  have hPres := s.measurePreserving_warmTransportSplitFreezeRecord t G hRoot hFrozen
  have hMeas := s.measurable_warmTransportMovingBranchWeight t G hRoot v r reg clearance cap visitors fill ξ q
  have hInt := s.integrable_warmTransportMovingBranchWeight t G hRoot v r reg clearance cap visitors fill ξ hq hq₁
  have hPart : (∫ z, f z ∂ν) = ∫ p, w p ∂(νFixed).prod μMoving := by
    exact ((hPres.symm split).integral_comp' f).symm
  have hPull : (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity ν f z)) =
      (fun p ↦ ENNReal.ofReal (deletionNormalizedDensity ((νFixed).prod μMoving) w p)) ∘ split := by
    funext z
    unfold deletionNormalizedDensity
    change ENNReal.ofReal (f z / (∫ z, f z ∂ν)) =
      ENNReal.ofReal (w (split z) / (∫ p, w p ∂(νFixed).prod μMoving))
    rw [hPart]
    have hW : w (split z) = f z := congrArg f ((split).symm_apply_apply z)
    rw [hW]
  have hNormMeas : Measurable (fun p : Fixed × B ↦
      ENNReal.ofReal (deletionNormalizedDensity ((νFixed).prod μMoving) w p)) :=
    (hMeas.div_const _).ennreal_ofReal
  rw [hPull, map_withDensity_comp_of_preserving hPres hNormMeas,
    deletionExteriorMeasure_compProd νFixed μMoving hMeas (fun _ ↦ ENNReal.toReal_nonneg) hInt]

end
end BoseEinstein.OpenArmWholePeriodStitch
