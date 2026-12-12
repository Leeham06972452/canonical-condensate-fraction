import BoseEinstein.OpenArmWholePeriodCanonicalRemainder

/-! Physical retained-home tests on the measured whole-period remainder. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

/-- The physical anchor of one root arm remains present in the
root-removed frozen record. -/
def rootRecordAnchor (d : Fin 2) (z : s.OpenRootFreezeRecord t.root t.frozen) : Torus b.side :=
  s.observedFreezeAnchor t.frozen ((s.splitRootExposed t.root).symm (0, z.1.1)) ⟨(t.root, d), t.root_unfrozen⟩

theorem measurable_rootRecordAnchor (d : Fin 2) : Measurable (s.rootRecordAnchor t d) :=
  (s.measurable_observedFreezeAnchor t.frozen ⟨(t.root, d), t.root_unfrozen⟩).comp
    ((s.splitRootExposed t.root).symm.measurable.comp (measurable_const.prodMk measurable_fst.fst))

end OpenArmWholePeriodStitch

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "s" => fun p ↦ WholePeriodCanonicalRawBranch.stitch (b := b) (T := T) (k := k) p
local notation "t" => fun p ↦ WholePeriodCanonicalRawBranch.tag (b := b) (T := T) (k := k) p
local notation "F" => fun p ↦ OpenArmWholePeriodStitch.FreeRootTag.frozen (t p)
local notation "root" => fun p ↦ OpenArmWholePeriodStitch.FreeRootTag.root (t p)
local notation "D" => fun p ↦ WholePeriodCanonicalRawBranch.recorded (b := b) (T := T) (k := k) p
local notation "fill" => fun p ↦ OpenArmWholePeriodStitch.canonicalFreezeFill (s p) (root p)
local notation "hFree" => fun p ↦ OpenArmWholePeriodStitch.active_of_not_mem_recordedNames (s p) (t p)
local notation "hFrozen" => fun p ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_frozen (s p) (t p)
local notation "hSelected" => fun p ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_selected (s p) (t p)
local notation "Z" => fun p ↦ OpenArmWholePeriodStitch.OpenRootFreezeRecord (s p) (root p) (F p)
local notation "μ" => wholePeriodCanonicalRemainderReference b T k v
local notation "grouped" => wholePeriodCanonicalRemainderDensity b T k v r reg clearance cap visitors
local notation "branch" => fun p a c ↦ OpenArmWholePeriodStitch.canonicalFibreOpenPositiveWeight (s p)
  (D p) (t p) (hFree p) (hFrozen p) (hSelected p) a c v r reg clearance cap visitors (fill p)

private def crossedRootAnchor (p : Raw) (a : p.Left) (c : p.Right) (d : Fin 2) (z : Z p) : Torus b.side :=
  let B := (s p).canonicalFibreRootRemovedFreezeRecordEquiv (D p) a c (hFree p) (root p) (F p)
  (p.crossedStitch a c).rootRecordAnchor (p.crossedTag a c) d (B z)

private theorem measurable_crossedRootAnchor (p : Raw) (a : p.Left) (c : p.Right) (d : Fin 2) :
    Measurable (crossedRootAnchor b T k p a c d) :=
  ((p.crossedStitch a c).measurable_rootRecordAnchor (p.crossedTag a c) d).comp
    ((s p).canonicalFibreRootRemovedFreezeRecordEquiv (D p) a c (hFree p) (root p) (F p)).measurable

/-- Keep a term when the distinguished incoming anchor lies in the home
and the two physical anchors are within the retention radius. -/
def wholePeriodCanonicalRetainedRootSet (p : Raw) (a : p.Left) (c : p.Right) (home : Set (Torus b.side)) : Set (Z p) :=
  {z | crossedRootAnchor b T k p a c 0 z ∈ home ∧
    torusDistance b.side (crossedRootAnchor b T k p a c 0 z) (crossedRootAnchor b T k p a c 1 z) ≤ r}

local notation "keep" => wholePeriodCanonicalRetainedRootSet b T k r

theorem measurableSet_wholePeriodCanonicalRetainedRootSet (p : Raw) (a : p.Left) (c : p.Right)
    (home : Set (Torus b.side)) (hHome : MeasurableSet home) : MeasurableSet (keep p a c home) :=
  let h₀ := measurable_crossedRootAnchor b T k p a c 0
  let h₁ := measurable_crossedRootAnchor b T k p a c 1
  (h₀ hHome).inter (measurableSet_le ((continuous_torusDistance b.side).measurable.comp (h₀.prodMk h₁)) measurable_const)

/-- The actual diagonal density restricted after grouping to pairs
retained at one physical home. The terminal position is still visible. -/
def wholePeriodCanonicalTerminalProfile (q : ℝ) (home : Set (Torus b.side)) (x : Torus b.side) (z : Rem) : ℝ≥0∞ :=
  let p := rep z.1
  ∑ a : p.Left, ∑ c : p.Right, (keep p a c home).indicator (branch p a c q x x) z.2

local notation "profile" => wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors

open private measurable_wholePeriodRemainder_of_fibres from BoseEinstein.OpenArmWholePeriodCanonicalRemainder

set_option maxHeartbeats 1000000 in
theorem measurable_wholePeriodCanonicalTerminalProfile (q : ℝ) (home : Set (Torus b.side)) (hHome : MeasurableSet home)
    (x : Torus b.side) : Measurable (profile q home x) := by
  apply measurable_wholePeriodRemainder_of_fibres b T k
  intro i
  let p := rep i
  change Measurable (fun z : Z p ↦ ∑ a : p.Left, ∑ c : p.Right,
    (keep p a c home).indicator (branch p a c q x x) z)
  have hW (a : p.Left) (c : p.Right) : Measurable (branch p a c q x x) :=
    (s p).measurable_canonicalFibreOpenPositiveWeight (D p) (t p) (hFree p) (hFrozen p) (hSelected p)
        v r reg clearance cap visitors (fill p) a c q x x
  exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun c _ ↦
    (hW a c).indicator (measurableSet_wholePeriodCanonicalRetainedRootSet b T k r p a c home hHome)

theorem wholePeriodCanonicalTerminalProfile_le (q : ℝ) (home : Set (Torus b.side)) (x : Torus b.side) :
    profile q home x ≤ grouped q x x := by
  intro z
  unfold wholePeriodCanonicalTerminalProfile wholePeriodCanonicalRemainderDensity
    OpenArmWholePeriodStitch.canonicalFibreGroupedPositiveWeight
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro c _
  exact indicator_le_self' (fun _ _ ↦ bot_le) z.2

/-- The canonical kernel bounds the actual physical retained-home
pointwise affinity before averaging the endpoint positions. -/
theorem wholePeriodCanonicalRetainedHomeAffinity_le_openCycleKernel {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (q : ℝ) (x y : Torus b.side) (home₁ home₂ : Set (Torus b.side))
    (hXY : WholePeriodCanonicalPositiveMarginals b v T k r reg clearance cap visitors q x y)
    (hYX : WholePeriodCanonicalPositiveMarginals b v T k r reg clearance cap visitors q y x) :
    (∫⁻ z, (profile q home₁ x z * profile q home₂ y z) ^ (1 / 2 : ℝ) ∂μ α) ≤ canonicalOpenCycleKernel b v T x y :=
  lintegral_wholePeriodCanonicalTerminalAffinity_le_openCycleKernel b T k v r reg clearance cap visitors
    hα hα₁ q x y hXY hYX (profile q home₁ x) (profile q home₂ y)
      (wholePeriodCanonicalTerminalProfile_le b T k v r reg clearance cap visitors q home₁ x)
      (wholePeriodCanonicalTerminalProfile_le b T k v r reg clearance cap visitors q home₂ y)

end
end BoseEinstein
