import BoseEinstein.WarmTransportPhysicalTiltFittedPartition
import BoseEinstein.WarmTransportSubrouteExtraMask

/-! The common warm edge density uses a measured region where the two
actual retained unaries both have their physical lower bound. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
attribute [local irreducible] warmTransportOrderedNormalizedUnary

variable {b : Box} {k n N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Child N) (i j : Fin (n + 1)) (low : ℝ)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "μ" => (volume : Measure X)

def warmTransportCommonEdgeAllowed (a : Held) : Set X :=
  torusMeshCell b.side site ∩ {x | low ≤ f i (a, x)} ∩ {x | low ≤ f j (a, x)}

local notation "allowed" =>
  s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill site i j low

/-- Uniform probability density on the measured common region of the
source cell supplied by both incident physical unaries. -/
def warmTransportCommonEdgeTarget (a : Held) : X → ℝ :=
  deletionNormalizedDensity volume ((allowed a).indicator (fun _ ↦ 1))

local notation "edge" =>
  s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill site i j low

variable [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm]

theorem measurableSet_warmTransportCommonEdgeAllowed :
    MeasurableSet {p : Held × X | p.2 ∈ allowed p.1} := by
  have hf (l : Fin (n + 1)) : Measurable (f l) :=
    s.measurable_warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen l
  exact (((measurableSet_torusMeshCell b.side site).preimage measurable_snd).inter
    (measurableSet_le measurable_const (hf i))).inter (measurableSet_le measurable_const (hf j))

theorem measurable_warmTransportCommonEdgeTarget :
    Measurable (fun p : Held × X ↦ edge p.1 p.2) := by
  let A := {p : Held × X | p.2 ∈ allowed p.1}
  let u (p : Held × X) : ℝ := A.indicator (fun _ ↦ 1) p
  have hu : Measurable u := measurable_const.indicator
    (s.measurableSet_warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill site i j low)
  have hZ : Measurable (fun a : Held ↦ ∫ x, u (a, x)) :=
    hu.stronglyMeasurable.integral_prod_right'.measurable
  have hU (p : Held × X) : u p = (allowed p.1).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
    by_cases h : p ∈ A
    · exact (indicator_of_mem h _).trans (indicator_of_mem (show p.2 ∈ allowed p.1 from h)
        (fun _ : X ↦ (1 : ℝ))).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem (show p.2 ∉ allowed p.1 from h)
        (fun _ : X ↦ (1 : ℝ))).symm
  convert hu.div (hZ.comp measurable_fst) using 1
  funext p
  change _ = u p / ∫ y, u (p.1, y)
  unfold warmTransportCommonEdgeTarget deletionNormalizedDensity
  rw [hU p]
  exact congrArg (_ / ·) (integral_congr_ae (ae_of_all _ fun y ↦ (hU (p.1, y)).symm))

/-- A local half-cell volume bound gives a normalized physical target
with the required pointwise domination of both incident unaries. -/
theorem warmTransportCommonEdgeTarget_domination (a : Held) (hN : 0 < N) (hLow : 0 < low)
    (hVolume : torusMeshWidth b.side N ^ 3 / 2 ≤ (volume : Measure X).real (allowed a)) :
    let C := 2 / (torusMeshWidth b.side N ^ 3 * low)
    Integrable (edge a) volume ∧ (∫ x, edge a x) = 1 ∧
      (∀ x, 0 ≤ edge a x) ∧
      (∀ x, edge a x ≤ C * f i (a, x) ∧ edge a x ≤ C * f j (a, x)) := by
  intro C
  let w := torusMeshWidth b.side N
  have hw : 0 < w := div_pos b.side.property (Nat.cast_pos.mpr hN)
  have ha : MeasurableSet (allowed a) := measurable_prodMk_left
    (s.measurableSet_warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill site i j low)
  let Z := ∫ x, (allowed a).indicator (fun _ ↦ (1 : ℝ)) x
  have hZ : w ^ 3 / 2 ≤ Z := by
    rw [show Z = (volume : Measure X).real (allowed a) from by
      change (∫ x, (allowed a).indicator (fun _ ↦ (1 : ℝ)) x) = _
      rw [integral_indicator_const _ ha, smul_eq_mul, mul_one]]
    exact hVolume
  have hp : 0 < Z := (by positivity : 0 < w ^ 3 / 2).trans_le hZ
  have hDenom : 0 < C := by change 0 < 2 / (w ^ 3 * low); positivity
  have hf (l : Fin (n + 1)) (x : X) : 0 ≤ f l (a, x) :=
    s.warmTransportOrderedNormalizedUnary_nonneg t all hAll hFrozen v r reg clearance cap visitors fill l (a, x)
  refine ⟨((integrable_const (1 : ℝ)).indicator ha).div_const _, deletionNormalizedDensity_integral hp.ne',
    fun x ↦ div_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) hp.le, ?_⟩
  intro x
  change (allowed a).indicator (fun _ ↦ (1 : ℝ)) x / Z ≤ C * f i (a, x) ∧
    (allowed a).indicator (fun _ ↦ (1 : ℝ)) x / Z ≤ C * f j (a, x)
  by_cases hx : x ∈ allowed a
  · rw [indicator_of_mem hx]
    have hfloor : 1 / Z ≤ C * low := by
      calc
        _ ≤ 1 / (w ^ 3 / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hZ
        _ = C * low := by
          change 1 / (w ^ 3 / 2) = 2 / (w ^ 3 * low) * low
          field_simp
    exact ⟨hfloor.trans (mul_le_mul_of_nonneg_left hx.1.2 hDenom.le),
      hfloor.trans (mul_le_mul_of_nonneg_left hx.2 hDenom.le)⟩
  · rw [indicator_of_notMem hx, zero_div]
    exact ⟨mul_nonneg hDenom.le (hf i x), mul_nonneg hDenom.le (hf j x)⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
