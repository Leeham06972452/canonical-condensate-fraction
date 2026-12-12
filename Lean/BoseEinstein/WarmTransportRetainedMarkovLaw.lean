import BoseEinstein.WarmTransportRetainedClosedStratum
import BoseEinstein.CanonicalSubperiodTerminalCommonEnvironment

/-! # A Markov version of the physical warm held-coordinate conditional -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

open private gibbsKernel_exists_markov_version from BoseEinstein.CanonicalSubperiodTerminalCommonEnvironment

set_option quotPrecheck false

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "coordVolume" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "retain" => s.warmTransportRetainedMovingSet t
local notation "heldEvent" => s.warmTransportClosedRetainedHeldEvent t mark hRoot

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q t.selection

set_option maxHeartbeats 1700000 in
/-- The actual retained-set stratum has a Markov conditional version
on the exact held marginal, with the same Gibbs conditional almost everywhere. -/
theorem exists_markov_warmTransportRetainedClosedStratum
    (hFrozen : Disjoint G F) (sites : Set X) (hSites : MeasurableSet sites)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    let P := ((closed q) univ)⁻¹ • closed q
    let μ := (deletionExteriorMeasure ν coordVolume (w q)).restrict (heldEvent r sites)
    ∃ κ : Kernel Held (Fin (m + 1) → X), IsMarkovKernel κ ∧
      (κ =ᵐ[μ] deletionExteriorConditional coordVolume (w q)) ∧
      ((P.restrict {z : C | retain r sites z.1.1 = G}).map E) = μ ⊗ₘ κ := by
  intro P μ
  let ν₀ := deletionExteriorMeasure ν coordVolume (w q)
  let K := deletionExteriorConditional coordVolume (w q)
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite ν₀ := by unfold ν₀; infer_instance
  let _ : SigmaFinite μ := by change SigmaFinite (ν₀.restrict (heldEvent r sites)); infer_instance
  have hW := s.measurable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q
  have hW₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t mark hRoot v r reg clearance cap visitors fill q
  have hPositive : ∀ᵐ a ∂μ, 0 < ∫ u, w q (a, u) ∂coordVolume :=
    ae_restrict_of_ae (deletionExteriorMeasure_ae_partition_pos ν coordVolume hW hW₀)
  have hMarg : (μ ⊗ₘ K).map Prod.fst = μ := by
    ext U hU
    have hPre : Prod.fst ⁻¹' U = U ×ˢ (univ : Set (Fin (m + 1) → X)) := by ext p; simp
    rw [Measure.map_apply measurable_fst hU, hPre, Measure.compProd_apply_prod hU MeasurableSet.univ,
      ← setLIntegral_one]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hPositive] with a ha
    exact deletionExteriorConditional_apply_univ coordVolume hW hW₀ ha
  obtain ⟨κ, hκ, hVersion⟩ := gibbsKernel_exists_markov_version μ coordVolume (fun _ ↦ (0 : X)) hW hW₀ hMarg
  let _ : IsMarkovKernel κ := hκ
  refine ⟨κ, hκ, hVersion, ?_⟩
  exact (s.map_normalized_warmTransportPhysicalClosedRecordLaw_restrict_retainedSet t mark hRoot
    v r reg clearance cap visitors fill hFrozen sites hSites hq hq₁).trans (Measure.compProd_congr hVersion.symm)

end
end BoseEinstein.OpenArmWholePeriodStitch
