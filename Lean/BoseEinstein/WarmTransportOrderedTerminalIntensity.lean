import BoseEinstein.WarmTransportOrderedHomeLabels
import BoseEinstein.WarmTransportOrderedUnaryMeasurable

/-! The exact warm route unary mass supplies the measured terminal
intensity and the endpoint label draw on the held environment. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute
open private deletionEndpointSampler_apply from BoseEinstein.DeletionTransportEndpointSampler

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "M" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "S" => s.splitRootFreezeRecord F t.root
local notation "arm[" i "]" => (⟨(mark i, (0 : Fin 2)),
  fun h ↦ Finset.disjoint_left.mp hFrozen (deletionOrderedRouteLabels mark i).property h⟩ : RemainingArm F)

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "unary" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen

/-- The exact unary choice weight on the measured held environment. -/
def warmTransportOrderedEndpointLabelWeight (α : ℝ) (home U : Set X) (i : Fin (m + 1)) (a : Held) : ℝ :=
  warmTransportEndpointLabelWeight volume U α (labels home) unary i a

theorem measurable_warmTransportOrderedEndpointLabelWeight (α : ℝ) (home U : Set X)
    (hHome : MeasurableSet home) (i : Fin (m + 1)) :
    Measurable (s.warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance cap visitors fill α home U i) :=
  measurable_warmTransportEndpointLabelWeight volume U α (labels home) unary
    (s.measurableSet_mem_warmTransportOrderedHomeLabels t mark hRoot hFrozen home hHome)
    (s.measurable_warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen) i

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
/-- The measured total label weight is the physical terminal intensity
of the normalized held unary probabilities. -/
theorem deletionLabelWeight_warmTransportOrderedEndpointLabelWeight (α : ℝ) (home U : Set X) (a : Held) :
    deletionLabelWeight
        (s.warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance cap visitors fill α home U) a =
      deletionEndpointIntensity (μ := volume) (labels home a) U α (fun i x ↦ unary i (a, x)) :=
  deletionLabelWeight_warmTransportEndpointLabelWeight volume U α (labels home) unary a

local notation "effWeight" => s.warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance cap visitors fill
local notation "det" => fun i : Fin (m + 1) ↦ @Kernel.const Held (Fin (m + 1)) _ _ (Measure.dirac i)

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportOrderedNormalizedUnary_nonneg (i : Fin (m + 1)) (p : Held × X) :
    0 ≤ unary i p :=
  div_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)

/-- The measured terminal site draws an original physical label with
probability proportional to the normalized unary mass in the terminal
region. The fallback is used at zero total intensity. -/
def warmTransportOrderedTerminalLabelKernel (α : ℝ) (home U : Set X) (hHome : MeasurableSet home) :
    Kernel Held (Fin (m + 1)) :=
  deletionEndpointSampler det (det 0) (effWeight α home U)
    (s.measurable_warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance cap visitors fill α home U hHome)

theorem isMarkovKernel_warmTransportOrderedTerminalLabelKernel {α : ℝ} (hα : 0 ≤ α)
    (home U : Set X) (hHome : MeasurableSet home) :
    IsMarkovKernel (s.warmTransportOrderedTerminalLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
      α home U hHome) :=
  isMarkovKernel_deletionEndpointSampler det (det 0) (effWeight α home U) _
    (warmTransportEndpointLabelWeight_nonneg volume U hα (labels home) unary
      (s.warmTransportOrderedNormalizedUnary_nonneg t mark hRoot hFrozen v r reg clearance cap visitors fill))

theorem warmTransportOrderedTerminalLabelKernel_real_singleton
    {α : ℝ} (hα : 0 ≤ α) (home U : Set X) (hHome : MeasurableSet home)
    (hDenom : α * (volume : Measure X).real U ≠ 0) (a : Held)
    (hPos : 0 < deletionLabelWeight (effWeight α home U) a) (i : Fin (m + 1)) :
    (s.warmTransportOrderedTerminalLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
      α home U hHome a).real {i} =
      deletionEndpointLabelProbability (μ := volume) (labels home a) U (fun j x ↦ unary j (a, x)) i := by
  rw [warmTransportOrderedTerminalLabelKernel, Measure.real_def, deletionEndpointSampler_apply,
    ite_eq_right hPos.ne']
  have hDet (j : Fin (m + 1)) : (det j) a {i} = if j = i then 1 else 0 := by
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_singleton i)]
    by_cases h : j = i <;> simp [h]
  simp only [hDet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hWeight : 0 ≤ effWeight α home U i a := warmTransportEndpointLabelWeight_nonneg volume U hα (labels home) unary
    (s.warmTransportOrderedNormalizedUnary_nonneg t mark hRoot hFrozen v r reg clearance cap visitors fill) i a
  rw [ENNReal.toReal_ofReal (div_nonneg hWeight hPos.le)]
  unfold warmTransportOrderedEndpointLabelWeight
  convert warmTransportEndpointLabelWeight_div_eq_probability volume U hDenom (labels home) unary i a using 1
  congr 1

end
end BoseEinstein.OpenArmWholePeriodStitch

