import BoseEinstein.WarmTransportCommonTiltReadout

/-! A measured physical route readout can use a deterministic filling
on zero-partition fibres and still keep its exact positive law. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false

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
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "W" => s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "endIndex" => fun second : Bool ↦ if second then Fin.last m else (0 : Fin (m + 1))
local notation "Rem" => fun second : Bool ↦ s.RootRemovedFreezeRecord F (R (endIndex second))
local notation "erase" => s.warmTransportCommonTiltErase t all ordered hRoute
local notation "readout" => s.warmTransportCommonTiltReadout t all hAll hFrozen ordered hRoute
  v r reg clearance cap visitors fill site low

private theorem measurableSet_warmTransportCommonTiltPositive (second : Bool) :
    MeasurableSet {a : Held | 0 < ∫ u, W second (a, u) ∂ρ} := by
  have hW := s.measurable_warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute
    v r reg clearance cap visitors fill site low second
  exact measurableSet_lt measurable_const hW.stronglyMeasurable.integral_prod_right'.measurable

/-- The actual tilted-remainder kernel is Markov after a measurable
filling of the zero-partition fibres. -/
def warmTransportCommonTiltMarkovReadout (second : Bool) : Kernel Held (Rem second) :=
  Kernel.piecewise
    (measurableSet_warmTransportCommonTiltPositive s t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill
      site low second)
    (readout second)
    (Kernel.deterministic (fun a ↦ erase second (a, fun _ ↦ 0))
      ((s.measurable_warmTransportCommonTiltErase t all ordered hRoute second).comp
        (measurable_id.prodMk measurable_const)))

local notation "K" => s.warmTransportCommonTiltMarkovReadout t all hAll hFrozen ordered hRoute
  v r reg clearance cap visitors fill site low

theorem warmTransportCommonTiltMarkovReadout_eq_of_pos (second : Bool) (a : Held)
    (hPos : 0 < ∫ u, W second (a, u) ∂ρ) : K second a = readout second a := by
  have hp : a ∈ {a : Held | 0 < ∫ u, W second (a, u) ∂ρ} := hPos
  rw [warmTransportCommonTiltMarkovReadout, Kernel.piecewise_apply, ite_eq_left hp]

instance isMarkovKernel_warmTransportCommonTiltMarkovReadout (second : Bool) : IsMarkovKernel (K second) := by
  refine ⟨fun a ↦ ⟨?_⟩⟩
  by_cases h : 0 < ∫ u, W second (a, u) ∂ρ
  · rw [s.warmTransportCommonTiltMarkovReadout_eq_of_pos t all hAll hFrozen ordered hRoute v r reg clearance
      cap visitors fill site low second a h]
    exact s.warmTransportCommonTiltReadout_apply_univ_of_pos t all hAll hFrozen ordered hRoute
      v r reg clearance cap visitors fill site low second a h
  · have hn : a ∉ {a : Held | 0 < ∫ u, W second (a, u) ∂ρ} := h
    rw [warmTransportCommonTiltMarkovReadout, Kernel.piecewise_apply, ite_eq_right hn, Kernel.deterministic_apply]
    exact measure_univ

/-- The measured law retains the exact physical joint-map identity on
every exterior law supported on positive tilted sections. -/
theorem warmTransportCommonTiltMarkovReadout_comp (ξ : Measure Held) [SFinite ξ] (second : Bool)
    (hPos : ∀ᵐ a ∂ξ, 0 < ∫ u, W second (a, u) ∂ρ) :
    K second ∘ₘ ξ = (ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map (erase second) := by
  rw [← s.warmTransportCommonTiltReadout_comp t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill
    site low ξ second]
  ext A hA
  rw [Measure.bind_apply hA (K second).aemeasurable, Measure.bind_apply hA (readout second).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hPos] with a ha
  rw [s.warmTransportCommonTiltMarkovReadout_eq_of_pos t all hAll hFrozen ordered hRoute v r reg clearance
    cap visitors fill site low second a ha]

end
end BoseEinstein.OpenArmWholePeriodStitch
