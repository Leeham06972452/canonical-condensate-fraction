import BoseEinstein.WarmTransportCommonTiltPhysicalComparison
import BoseEinstein.WarmTransportOrderedRouteErase

/-! The measured warm route conditional reads the actual physical
remainder after resampling either tilted route. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m → Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "R" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "E" => s.warmTransportOrderedClosedRoute t R hRoute
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "W" => s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "endIndex" => fun second : Bool ↦ if second then Fin.last m else (0 : Fin (m + 1))
local notation "Rem" => fun second : Bool ↦ s.RootRemovedFreezeRecord F (R (endIndex second))

def warmTransportCommonTiltErase (second : Bool) (p : Held × (Fin (m + 1) → X)) : Rem second :=
  (s.splitRootFreezeRecord F (R (endIndex second)) ((E).symm p)).1

local notation "erase" => warmTransportCommonTiltErase s t all ordered hRoute

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
theorem measurable_warmTransportCommonTiltErase (second : Bool) : Measurable (erase second) :=
  ((s.splitRootFreezeRecord F (R (endIndex second))).measurable.comp (E).symm.measurable).fst

/-- Measure the actual remainder of a resampled physical route. -/
def warmTransportCommonTiltReadout (second : Bool) : Kernel Held (Rem second) :=
  (Kernel.id ×ₖ deletionExteriorConditional ρ (W second)).map (erase second)

local notation "readout" => s.warmTransportCommonTiltReadout t all hAll hFrozen ordered hRoute
  v r reg clearance cap visitors fill site low

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportCommonTiltReadout_apply (second : Bool) (a : Held) :
    readout second a = (deletionExteriorConditional ρ (W second) a).map (fun u ↦ erase second (a, u)) := by
  rw [warmTransportCommonTiltReadout, Kernel.map_apply _ (measurable_warmTransportCommonTiltErase s t all ordered hRoute second),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map
      (measurable_warmTransportCommonTiltErase s t all ordered hRoute second) measurable_prodMk_left]
  rfl

theorem warmTransportCommonTiltReadout_apply_univ_of_pos (second : Bool) (a : Held)
    (hPos : 0 < ∫ u, W second (a, u) ∂ρ) : readout second a univ = 1 := by
  have hMeas := s.measurable_warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute
    v r reg clearance cap visitors fill site low second
  have h₀ := s.warmTransportCommonTiltWeight_nonneg t all hAll hFrozen v r reg clearance cap visitors fill
    ordered hRoute site low second
  have he : Measurable (fun u ↦ erase second (a, u)) :=
    (measurable_warmTransportCommonTiltErase s t all ordered hRoute second).comp measurable_prodMk_left
  rw [s.warmTransportCommonTiltReadout_apply, Measure.map_apply he MeasurableSet.univ, preimage_univ]
  exact deletionExteriorConditional_apply_univ ρ hMeas h₀ hPos

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
/-- On the actual weighted exterior, measuring the tilted conditional
kernel is the joint physical map used by the canonical TV comparison. -/
theorem warmTransportCommonTiltReadout_comp (ξ : Measure Held) [SFinite ξ] (second : Bool) :
    readout second ∘ₘ ξ = (ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map (erase second) := by
  ext A hA
  have hErase := measurable_warmTransportCommonTiltErase s t all ordered hRoute second
  rw [Measure.bind_apply hA (readout second).aemeasurable, Measure.map_apply hErase hA,
    Measure.compProd_apply (hErase hA)]
  apply lintegral_congr
  intro a
  have he : Measurable (fun u ↦ erase second (a, u)) := hErase.comp measurable_prodMk_left
  rw [s.warmTransportCommonTiltReadout_apply, Measure.map_apply he hA]
  rfl

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
/-- The two physical erasures agree with the ordered tail and initial
edge-slot readouts used in the named remainder transport. -/
theorem warmTransportCommonTiltErase_eq_ordered (second : Bool) (p : Held × (Fin (m + 1) → X)) :
    erase second p = s.warmTransportOrderedRouteErase t R hRoute (endIndex second)
      (p.1, fun j ↦ p.2 ((endIndex second).succAbove j)) := by
  have h := s.warmTransportOrderedRouteErase_eq t R hRoute (endIndex second) ((E).symm p)
  rw [(E).apply_symm_apply] at h
  exact h.symm

end
end BoseEinstein.OpenArmWholePeriodStitch
