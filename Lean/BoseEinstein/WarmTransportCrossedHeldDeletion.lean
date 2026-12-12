import BoseEinstein.WarmTransportHeldEndpointSampler
import BoseEinstein.WarmTransportCrossedCanonicalErasedKernel
import BoseEinstein.WarmTransportOrderedRouteErase

/-! Exact canonical terminal deletion from the held Gibbs sampler on a retained stratum. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 170000

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => @WholePeriodCanonicalRawBranch.recorded b T k p
local notation "In" => CanonicalAvailableAnchors D (Sigma.fst p)
local notation "Out" => CanonicalAvailableAnchors D (Sigma.fst (Sigma.snd p))
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => OpenArmWholePeriodStitch.RootRemovedFreezeRecord s F
  (@OpenArmWholePeriodStitch.FreeRootTag.root b k s t)

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)

local notation "base" => @WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative b T k p cross
local notation "a" => (base).1
local notation "c" => (base).2
local notation "st" => @WholePeriodCanonicalRawBranch.crossedStitch b T k p a c
local notation "active" => @WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark b T k p a c
local notation "C" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord st F

variable (route : Fin (m + 1) ↪ CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1)
  (j : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1) (hj : j ∉ Set.range route)

local notation "tag" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag b T k p a c j
local notation "mark" => Function.Embedding.trans route active
local notation "hRoot" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem b T k p a c m route j hj
local notation "hFrozen" => (@WholePeriodCanonicalRawBranch.warmTransportCrossedRouteSupport b T k p a c m route).1
local notation "Held" => @OpenArmWholePeriodStitch.WarmTransportOrderedHeld b k m st tag mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "E" => @OpenArmWholePeriodStitch.warmTransportOrderedClosedRoute b k m st tag mark hRoot
local notation "hit" => (st).warmTransportHeldEndpointHit tag mark hRoot hFrozen
local notation "retain" => (st).warmTransportRetainedMovingSet tag
local notation "S[" r "," sites "]" => {z : C | retain r sites z.1.1 = deletionOrderedRouteSupport mark}
local notation "hitPhysical[" r "," home "," U "," i "]" =>
  p.warmTransportCrossedPhysicalTerminalEvent a c i r home U
local notation "κName" => p.warmTransportCrossedEndpointNameKernel cross

/-- Reconstruct the closed record from its held coordinates and read it with
the exact original-name deletion kernel. -/
def warmTransportCrossedHeldEndpointReadout (i : Fin (m + 1)) : Kernel (Held × Pos) Y :=
  (κName (route i)).comap (E).symm (E).symm.measurable

instance isMarkovKernel_warmTransportCrossedHeldEndpointReadout (i : Fin (m + 1)) :
    IsMarkovKernel (p.warmTransportCrossedHeldEndpointReadout cross route j hj i) :=
  Kernel.IsMarkovKernel.comap (κName (route i)) (E).symm.measurable

/-- The readout is precisely canonical naming after erasing the selected
route coordinate and rebuilding the physical remainder. -/
theorem warmTransportCrossedHeldEndpointReadout_eq_erased (i : Fin (m + 1)) (z : Held × Pos) :
    p.warmTransportCrossedHeldEndpointReadout cross route j hj i z =
      p.warmTransportCrossedErasedNameKernel cross (route i)
        ((st).warmTransportOrderedRouteErase tag mark hRoot i (z.1, fun l ↦ z.2 (i.succAbove l))) := by
  let split := (st).splitRootFreezeRecord F (active (route i))
  let W := (E).symm z
  have hErase := (st).warmTransportOrderedRouteErase_eq tag mark hRoot i W
  simp only [W, MeasurableEquiv.apply_symm_apply] at hErase
  have hPush := p.warmTransportCrossedEndpointNameKernel_comp_eq_erased cross (route i) (Measure.dirac W)
  change (Measure.dirac W).bind (κName (route i)) =
    ((Measure.dirac W).map (Prod.fst ∘ split)).bind (p.warmTransportCrossedErasedNameKernel cross (route i)) at hPush
  erw [Measure.dirac_bind (κName (route i)).measurable, Measure.map_dirac' split.measurable.fst,
    Measure.dirac_bind (p.warmTransportCrossedErasedNameKernel cross (route i)).measurable] at hPush
  exact hPush.trans (congrArg (p.warmTransportCrossedErasedNameKernel cross (route i)) hErase.symm)

/-- Draw the terminal label with its exact conditional Gibbs hit weight,
sample the Gibbs positions conditioned on that hit, and canonically erase it. -/
def warmTransportCrossedHeldEndpointSampler (κ : Kernel Held Pos) [IsMarkovKernel κ]
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) (d : ℝ) : Kernel Held Y :=
  warmTransportHitEndpointSampler κ (hit home U)
    ((st).measurableSet_warmTransportHeldEndpointHit tag mark hRoot hFrozen hHome hU)
    (p.warmTransportCrossedHeldEndpointReadout cross route j hj)
    ((p.warmTransportCrossedHeldEndpointReadout cross route j hj 0).comap (fun e ↦ (e, fun _ ↦ 0))
      (measurable_id.prodMk measurable_const)) d

theorem isMarkovKernel_warmTransportCrossedHeldEndpointSampler (κ : Kernel Held Pos) [IsMarkovKernel κ]
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) {d : ℝ} (hd : 0 ≤ d) :
    IsMarkovKernel (p.warmTransportCrossedHeldEndpointSampler cross route j hj κ home U hHome hU d) := by
  let f : Held → Held × Pos := fun e ↦ (e, fun _ ↦ 0)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  let _ : IsMarkovKernel ((p.warmTransportCrossedHeldEndpointReadout cross route j hj 0).comap f hf) :=
    Kernel.IsMarkovKernel.comap _ hf
  exact isMarkovKernel_warmTransportHitEndpointSampler κ (hit home U) _
    (p.warmTransportCrossedHeldEndpointReadout cross route j hj) _ hd

private theorem mem_stratum_heldEndpointHit_iff (r : ℝ) (home sites U : Set X) (i : Fin (m + 1))
    (z : C) (hz : z ∈ S[r,sites]) :
    E z ∈ hit home U i ↔ z ∈ hitPhysical[r,home,U,route i] := by
  have hLabel := (st).mem_warmTransportOrderedHomeLabels_iff_retained tag mark hRoot hFrozen
    r home sites z hz i
  have hEnd : ((E z).2 i) = (st).physicalFreezeEnds z.1 (active (route i)) 0 := by
    erw [(st).warmTransportOrderedClosedRoute_position tag mark hRoot z i]
    simp only [OpenArmWholePeriodStitch.physicalFreezeEnds, OpenArmWholePeriodStitch.freezeMarkPosition,
      OpenArmWholePeriodStitch.projectLiftedExterior, (st).freezePins_eq_exposed]
    rfl
  change (i ∈ (st).warmTransportOrderedHomeLabels tag mark hRoot hFrozen home (E z).1 ∧ (E z).2 i ∈ U) ↔ _
  erw [hLabel, hEnd]
  let f := p.warmTransportCrossedFreeMark_unfrozen a c (route i)
  let u (d : Fin 2) : RemainingArm F := ⟨(active (route i), d), f⟩
  change (active (route i) ∈ retain r home z.1.1 ∧ (st).physicalFreezeEnds z.1 (active (route i)) 0 ∈ U) ↔
    (st).physicalFreezeEnds z.1 (active (route i)) 0 ∈ U ∧
      (st).observedFreezeAnchor F z.1.1 (u 0) ∈ home ∧
      torusDistance b.side ((st).observedFreezeAnchor F z.1.1 (u 0))
        ((st).observedFreezeAnchor F z.1.1 (u 1)) ≤ r
  constructor
  · rintro ⟨hKeep, hU⟩
    obtain ⟨_, _, _, hHome, hNear⟩ := (Finset.mem_filter.mp hKeep).2
    exact ⟨hU, hHome, hNear⟩
  · rintro ⟨hU, hHome, hNear⟩
    have hr : active (route i) ≠ (tag).root := fun he ↦ hRoot
      (he ▸ (deletionOrderedRouteLabels mark i).property)
    have hs (d : Fin 2) : (tag).selection (u d) = false := by
      cases h : (tag).selection (u d)
      · rfl
      · exact (p.warmTransportCrossedFreeMark_not_selected a c (route i) (u d) h rfl).elim
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hr, hs, hHome, hNear⟩, hU⟩

set_option maxHeartbeats 2300000 in
/-- With the measured held marginal of a physical retained stratum, the sampler
recovers the original canonical terminal-label contributions on that stratum. -/
theorem warmTransportCrossedHeldEndpointSampler_bind
    (P : Measure C) (ν : Measure Held) [IsFiniteMeasure ν] (κ : Kernel Held Pos) [IsMarkovKernel κ]
    (r : ℝ) (home sites U : Set X) (hHome : MeasurableSet home)
    (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSplit : (P.restrict S[r,sites]).map E = ν ⊗ₘ κ) {d : ℝ} (hd : 0 < d) :
    p.warmTransportCrossedHeldEndpointSampler cross route j hj κ home U hHome hU d ∘ₘ
      ν.withDensity (fun e ↦ ENNReal.ofReal
        ((∑ i ∈ (st).warmTransportOrderedHomeLabels tag mark hRoot hFrozen home e, (κ e).real {u | u i ∈ U}) / d)) =
      ∑ i, ENNReal.ofReal d⁻¹ •
        (κName (route i) ∘ₘ (P.restrict S[r,sites]).restrict (hitPhysical[r,home,U,route i])) := by
  unfold warmTransportCrossedHeldEndpointSampler
  simp_rw [← (st).deletionLabelWeight_warmTransportHeldEndpointHit tag mark hRoot hFrozen κ home U d]
  rw [warmTransportHitEndpointSampler_bind κ (hit home U) ν _ _ _ hd, ← hSplit]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let G := hit home U i
  let A := hitPhysical[r,home,U,route i]
  have hG : MeasurableSet G := (st).measurableSet_warmTransportHeldEndpointHit tag mark hRoot hFrozen hHome hU i
  have hS : MeasurableSet S[r,sites] :=
    ((st).measurableSet_warmTransportRetainedMovingSet_eq tag r sites hSites _).preimage measurable_fst.fst
  have hInter : (E ⁻¹' G) ∩ S[r,sites] = A ∩ S[r,sites] := by
    ext z
    constructor
    · rintro ⟨hz, hStrat⟩
      exact ⟨(p.mem_stratum_heldEndpointHit_iff cross route j hj r home sites U i z hStrat).mp hz, hStrat⟩
    · rintro ⟨hz, hStrat⟩
      exact ⟨(p.mem_stratum_heldEndpointHit_iff cross route j hj r home sites U i z hStrat).mpr hz, hStrat⟩
  erw [Measure.restrict_map (E).measurable hG, Measure.restrict_restrict' hS, hInter, ← Measure.restrict_restrict' hS]
  ext B hB
  erw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map ((p.warmTransportCrossedHeldEndpointReadout cross route j hj i).measurable_coe hB) (E).measurable]
  apply lintegral_congr
  intro z
  change κName (route i) ((E).symm (E z)) B = κName (route i) z B
  exact congrArg (fun q ↦ κName (route i) q B) ((E).symm_apply_apply z)

end
end BoseEinstein.WholePeriodCanonicalRawBranch
