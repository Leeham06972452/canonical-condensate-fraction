import BoseEinstein.WarmTransportRootDisintegration
import BoseEinstein.WarmTransportTerminalSummandMass

/-! Actual warm endpoint hit weights on the normalized physical
root-removed marginal. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OpenArmFreezeContext
open scoped ENNReal

noncomputable section

private theorem map_fst_restrict_compProd_rectangle
    {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    (ν : Measure E) [SFinite ν] (κ : Kernel E X) [IsSFiniteKernel κ]
    {G : Set E} {U : Set X} (hG : MeasurableSet G) (hU : MeasurableSet U) :
    ((ν ⊗ₘ κ).restrict (G ×ˢ U)).map Prod.fst = ν.withDensity (G.indicator (fun e ↦ κ e U)) := by
  ext B hB
  have hProd : Prod.fst ⁻¹' B ∩ (G ×ˢ U) = (B ∩ G) ×ˢ U := by
    ext x
    exact and_assoc.symm
  rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB), hProd,
    Measure.compProd_apply_prod (hB.inter hG) hU, withDensity_apply _ hB,
    lintegral_indicator hG, Measure.restrict_restrict hG, inter_comm G B]

namespace OpenArmWholePeriodStitch

set_option quotPrecheck false

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "split" => s.splitRootFreezeRecord t.frozen t.root
local notation "μ" => s.rootRemovedFreezeRecordMeasure t.frozen t.root
local notation "law" => s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors fill
local notation "W" => fun q (p : Z × X) ↦ s.openRootPositiveBranchWeight t v (Prod.snd p) (Prod.snd p)
  r reg clearance cap visitors fill q t.selection (Prod.fst p)
local notation "f" => fun q p ↦ ENNReal.toReal (W q p)
local notation "hit" => fun home U ↦ s.warmTransportClosedTerminalEvent t.frozen r home U ⟨t.root, t.root_unfrozen⟩

/-- The home and anchor-separation part of the actual terminal test is
a measurable function of the physical root-removed record. -/
def warmTransportRootHomeAllowed (home : Set X) : Set Z :=
  {z | s.rootRecordAnchor t 0 z ∈ home ∧
    torusDistance b.side (s.rootRecordAnchor t 0 z) (s.rootRecordAnchor t 1 z) ≤ r}

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
theorem measurableSet_warmTransportRootHomeAllowed (home : Set X) (hHome : MeasurableSet home) :
    MeasurableSet (s.warmTransportRootHomeAllowed t r home) := by
  let h₀ := s.measurable_rootRecordAnchor t 0
  let h₁ := s.measurable_rootRecordAnchor t 1
  exact (h₀ hHome).inter (measurableSet_le ((continuous_torusDistance b.side).measurable.comp (h₀.prodMk h₁))
    measurable_const)

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportClosedTerminalEvent_eq_splitRootPreimage (home U : Set X) :
    hit home U = split ⁻¹' (s.warmTransportRootHomeAllowed t r home ×ˢ U) := by
  ext z
  change s.physicalFreezeEnds z.1 t.root 0 ∈ U ∧
      s.observedFreezeAnchor t.frozen z.1.1 ⟨(t.root, 0), t.root_unfrozen⟩ ∈ home ∧
      torusDistance b.side (s.observedFreezeAnchor t.frozen z.1.1 ⟨(t.root, 0), t.root_unfrozen⟩)
        (s.observedFreezeAnchor t.frozen z.1.1 ⟨(t.root, 1), t.root_unfrozen⟩) ≤ r ↔
    (s.rootRecordAnchor t 0 (split z).1 ∈ home ∧
      torusDistance b.side (s.rootRecordAnchor t 0 (split z).1) (s.rootRecordAnchor t 1 (split z).1) ≤ r) ∧
      (split z).2 ∈ U
  rw [s.physicalFreezeEnds_eq_splitRootFreezeRecord t z 0,
    s.rootRecordAnchor_splitRootFreezeRecord t z 0, s.rootRecordAnchor_splitRootFreezeRecord t z 1]
  exact and_comm

set_option maxHeartbeats 1400000 in
/-- On the actual normalized selected law, terminal restriction followed
by deleting the physical endpoint weights the root-removed marginal
by its actual conditional hit probability on the retained home. -/
theorem map_normalized_warmTransportPhysicalClosedRecordLaw_terminalHit
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hMass : 0 < law q t.selection univ)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    let P := (law q t.selection univ)⁻¹ • law q t.selection
    let κ := deletionExteriorConditional volume (f q)
    let ν := deletionExteriorMeasure μ volume (f q)
    ((P.restrict (hit home U)).map (Prod.fst ∘ split)) =
      ν.withDensity ((s.warmTransportRootHomeAllowed t r home).indicator (fun z ↦ κ z U)) := by
  intro P κ ν
  let G := s.warmTransportRootHomeAllowed t r home
  have hG : MeasurableSet G := s.measurableSet_warmTransportRootHomeAllowed t r home hHome
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
  have hSplit : P.map split = ν ⊗ₘ κ :=
    s.map_normalized_warmTransportPhysicalClosedRecordLaw_splitRoot t v r reg clearance cap visitors fill hq hq₁ hMass
  rw [s.warmTransportClosedTerminalEvent_eq_splitRootPreimage t r home U,
    ← Measure.map_map measurable_fst (split).measurable, ← Measure.restrict_map (split).measurable (hG.prod hU),
    hSplit]
  exact map_fst_restrict_compProd_rectangle ν κ hG hU

end OpenArmWholePeriodStitch
end
end BoseEinstein
