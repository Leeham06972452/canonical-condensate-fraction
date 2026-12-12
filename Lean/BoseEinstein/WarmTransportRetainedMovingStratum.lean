import BoseEinstein.WarmTransportRetainedMovingSet

/-! The actual retained-set stratum restricts only the held marginal
in the exact physical Gibbs disintegration. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (H : Finset s.Active) (hRoot : t.root ∉ H)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "A" => ((s.WarmTransportFixedExposed t H hRoot → X) × s.ExteriorLiftArray) × (FrozenArm F → s.FreezeArm)
local notation "B" => s.WarmTransportMovingExposed t H hRoot → X
local notation "split" => s.warmTransportSplitFreezeRecord t H hRoot
local notation "fillRoot" => fun (ξ : X) (z : Z) ↦ (s.splitRootExposed t.root).symm (ξ, z.1.1)
local notation "retain" => s.warmTransportRetainedMovingSet t

/-- On a fixed held record the set of retained marks is determined
before the moving section is sampled. -/
theorem warmTransportRetainedMovingSet_splitFreezeRecord_symm (r : ℝ) (sites : Set X)
    (ξ : X) (a : A) (u : B) :
    retain r sites (fillRoot ξ ((split).symm (a, u))) =
      retain r sites (fillRoot ξ ((split).symm (a, fun _ ↦ 0))) := by
  let z := (split).symm (a, fun _ ↦ 0)
  let x (i : H) := u (s.warmTransportMovingExposedEquiv t H hRoot i)
  rw [s.warmTransportSplitFreezeRecord_symm_eq_edit t H hRoot a u]
  change retain r sites ((s.splitRootExposed t.root).symm (ξ, (s.warmTransportEditRemainder t H x z).1.1)) =
    retain r sites ((s.splitRootExposed t.root).symm (ξ, z.1.1))
  rw [s.insertRootExposed_warmTransportEditRemainder t H x hRoot,
    s.warmTransportRetainedMovingSet_warmSeamEditExposed t r sites]

/-- The event that the retained set is exactly this stratum's chosen
set, tested solely on its fixed physical record. -/
def warmTransportRetainedHeldEvent (r : ℝ) (sites : Set X) (ξ : X) : Set A :=
  {a | retain r sites (fillRoot ξ ((split).symm (a, fun _ ↦ 0))) = H}

theorem measurableSet_warmTransportRetainedHeldEvent (r : ℝ) (sites : Set X)
    (hSites : MeasurableSet sites) (ξ : X) : MeasurableSet (s.warmTransportRetainedHeldEvent t H hRoot r sites ξ) := by
  have hFill : Measurable (fillRoot ξ) := (s.splitRootExposed t.root).symm.measurable.comp
    (measurable_const.prodMk measurable_fst.fst)
  have hBase : Measurable (fun a : A ↦ (split).symm (a, fun _ ↦ 0)) :=
    (split).symm.measurable.comp (measurable_id.prodMk measurable_const)
  exact (hFill.comp hBase) (s.measurableSet_warmTransportRetainedMovingSet_eq t r sites hSites H)

theorem preimage_warmTransportRetainedHeldEvent (r : ℝ) (sites : Set X) (ξ : X) :
    {z : Z | retain r sites (fillRoot ξ z) = H} =
      split ⁻¹' (Prod.fst ⁻¹' s.warmTransportRetainedHeldEvent t H hRoot r sites ξ) := by
  ext z
  let p := split z
  change retain r sites (fillRoot ξ z) = H ↔ retain r sites (fillRoot ξ ((split).symm (p.1, fun _ ↦ 0))) = H
  have h := s.warmTransportRetainedMovingSet_splitFreezeRecord_symm t H hRoot r sites ξ p.1 p.2
  change retain r sites (fillRoot ξ ((split).symm p)) = _ at h
  rw [(split).symm_apply_apply] at h
  rw [h]

variable [Fintype s.Exterior] [Fintype s.Exposed]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "μ" => s.rootRemovedFreezeRecordMeasure F t.root
local notation "νFixed" => s.warmTransportFixedFreezeRecordMeasure t H hRoot
local notation "μMoving" => (Measure.pi fun _ : s.WarmTransportMovingExposed t H hRoot ↦ (volume : Measure X))

set_option maxHeartbeats 1150000 in
/-- The retained-set stratum retains the same moving Gibbs conditional
law, with its exact exterior marginal restricted on the fixed record. -/
theorem map_normalized_warmTransportMovingBranch_restrict_retainedSet
    (hFrozen : Disjoint H F) (ξ : X) (sites : Set X) (hSites : MeasurableSet sites)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    let w := s.warmTransportMovingBranchWeight t H hRoot v r reg clearance cap visitors fill ξ q
    let f (z : Z) := (s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection z).toReal
    let law := (μ).withDensity (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity μ f z))
    ((law.restrict {z : Z | retain r sites (fillRoot ξ z) = H}).map split) =
      ((deletionExteriorMeasure νFixed μMoving w).restrict (s.warmTransportRetainedHeldEvent t H hRoot r sites ξ)) ⊗ₘ
        deletionExteriorConditional μMoving w := by
  intro w f law
  let B₀ := s.warmTransportRetainedHeldEvent t H hRoot r sites ξ
  let ν := deletionExteriorMeasure νFixed μMoving w
  let κ := deletionExteriorConditional μMoving w
  let _ : SigmaFinite νFixed := IsFiniteMeasure.toSigmaFinite _
  have hB : MeasurableSet B₀ := s.measurableSet_warmTransportRetainedHeldEvent t H hRoot r sites hSites ξ
  have hMap : law.map split = ν ⊗ₘ κ :=
    s.map_normalized_warmTransportMovingBranch t H hRoot v r reg clearance cap visitors fill hFrozen ξ hq hq₁
  rw [s.preimage_warmTransportRetainedHeldEvent t H hRoot r sites ξ, ← Measure.restrict_map
    (split).measurable (measurable_fst hB), hMap]
  have hInd : Measurable (B₀.indicator (1 : A → ℝ≥0∞)) := measurable_const.indicator hB
  change (ν ⊗ₘ κ).restrict (Prod.fst ⁻¹' B₀) = (ν.restrict B₀) ⊗ₘ κ
  rw [← withDensity_indicator_one hB, Measure.withDensity_compProd hInd,
    ← withDensity_indicator_one (measurable_fst hB)]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
