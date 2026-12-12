import BoseEinstein.WarmTransportCrossedHeldNamedAssembly
import BoseEinstein.WarmTransportHeldUnaryComparison

/-! The actual crossed Gibbs conditional on each physical held fibre. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "orig" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k orig t
local notation "Y" => (orig).RootRemovedFreezeRecord F (t).root
local notation "reserved" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p

open private warmTransportCrossedHeld_support from BoseEinstein.WarmTransportCrossedHeldNamedAssembly
open private warmTransportHeldEvent_selection from BoseEinstein.WarmTransportHeldUnaryComparison

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
  CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "Index" => WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p
local notation "rep" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "a" => (rep).1
local notation "c" => (rep).2
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p a c
local notation "active" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p a c
local notation "tag" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p a c reserved
local notation "order[" j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder p j
local notation "mark[" j "]" => (order[j]).trans active
local notation "hRoot[" j "]" => p.warmTransportCrossedAuxiliaryTag_notMem a c order[j] reserved
  (p.warmTransportCrossedHeldOrder_noReserve j)
local notation "hFrozen[" j "]" => (p.warmTransportCrossedRouteSupport a c order[j]).1
local notation "E[" j "]" => (st).warmTransportOrderedClosedRoute tag mark[j] hRoot[j]
local notation "H[" j "]" => (st).WarmTransportOrderedHeld tag mark[j] hRoot[j]
local notation "Pos[" j "]" => Fin ((j).val.card - 1 + 1) → X
local notation "fill" => (orig).canonicalFreezeFill (t).root
local notation "P[" q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q
local notation "ν[" q "," sites "," j "]" => p.warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors q sites j
local notation "B[" sites "," j "]" => (st).warmTransportClosedRetainedHeldEvent tag mark[j] hRoot[j] r sites
local notation "ρ[" j "]" => Measure.pi (fun _ : Fin ((j).val.card - 1 + 1) ↦ (volume : Measure X))
local notation "ν₀[" j "]" => (st).warmTransportOrderedHeldMeasure tag mark[j] hRoot[j]
local notation "weight[" q "," j "]" => (st).warmTransportOrderedClosedRouteWeight tag mark[j] hRoot[j]
  v r reg clearance cap visitors fill q

/-- The actual raw crossed held fibre is the normalized retained
exterior marginal multiplied by the original crossed source mass. -/
theorem warmTransportCrossedHeldFibreMeasure_eq_smul_exterior
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites) (j : Index) :
    ν[q,sites,j] = (P[q] univ) •
      (deletionExteriorMeasure ν₀[j] ρ[j] weight[q,j]).restrict B[sites,j] := by
  let P : Measure ((st).PhysicalFreezeBranchRecord (tag).frozen) := P[q]
  let m := P univ
  let P' := m⁻¹ • P
  let S := (st).warmTransportClosedRetainedStratum tag r sites (j.val.map active)
  let ext := (deletionExteriorMeasure ν₀[j] ρ[j] weight[q,j]).restrict B[sites,j]
  let _ : IsFiniteMeasure P := p.isFiniteMeasure_warmTransportCrossedHeldSource cross v r reg clearance cap visitors
    hq hq₁
  have hP : m • P' = P := by
    by_cases h0 : m = 0
    · rw [h0, zero_smul]
      exact (Measure.measure_univ_eq_zero.mp h0).symm
    · unfold P'
      rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P univ), one_smul]
  have hLaw : P = (st).warmTransportPhysicalClosedRecordLaw (tag).frozen v r reg clearance cap visitors
      fill q (tag).selection := wholePeriodCanonicalTerminalSelectedRecord_eq_closed v r reg clearance cap visitors p a c q
  have hS : S = {z | (st).warmTransportRetainedMovingSet tag r sites z.1.1 = deletionOrderedRouteSupport mark[j]} := by
    dsimp only [S]
    rw [warmTransportCrossedHeld_support p cross j]
    rfl
  obtain ⟨κ, hκ, _, hMap⟩ := (st).exists_markov_warmTransportRetainedClosedStratum tag mark[j] hRoot[j]
    v r reg clearance cap visitors fill hFrozen[j] sites hSites hq hq₁
  let _ : IsMarkovKernel κ := hκ
  let _ : SigmaFinite (ν₀[j]) := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite ext := by unfold ext; infer_instance
  have hSplit : (P'.restrict S).map E[j] = ext ⊗ₘ κ := by
    dsimp only [P', m]
    rw [hLaw, hS]
    exact hMap
  have hScale := congrArg Measure.fst (congrArg (fun μ : Measure (H[j] × Pos[j]) ↦ m • μ) hSplit)
  change ((m • (P'.restrict S).map E[j]).map Prod.fst) = ((m • (ext ⊗ₘ κ)).map Prod.fst) at hScale
  rw [← Measure.map_smul _ (E[j]).measurable.aemeasurable, ← Measure.restrict_smul, hP,
    Measure.map_smul _ measurable_fst.aemeasurable] at hScale
  exact hScale.trans (congrArg (m • ·) (Measure.fst_compProd ext κ))

/-- The canonical Gibbs kernel chosen on the actual crossed retained
fibre is the normalized raw warm Gibbs law almost everywhere, with
positive full-fibre partition. -/
theorem ae_warmTransportCrossedHeldGibbsKernel_eq_normalized_raw
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites) (j : Index) :
    let κ := p.warmTransportCrossedHeldGibbsKernel cross v r reg clearance cap visitors hq hq₁ hSites j
    let raw := (st).warmTransportOrderedClosedRouteUnary tag mark[j] hRoot[j]
      v r reg clearance cap visitors fill hFrozen[j]
    let bad := fun x y ↦ torusDistance b.side x y ≤ clearance
    ∀ᵐ e ∂ν[q,sites,j],
      (0 < ∫ u, deletionCompleteGibbsWeight bad (raw e) u ∂ρ[j]) ∧
      κ e = (ρ[j]).withDensity (fun u ↦ ENNReal.ofReal
        (deletionNormalizedDensity ρ[j] (deletionCompleteGibbsWeight bad (raw e)) u)) := by
  intro κ raw bad
  have hExterior := p.warmTransportCrossedHeldFibreMeasure_eq_smul_exterior cross v r reg clearance cap
    visitors hq hq₁ hSites j
  have hVersion := (p.exists_markov_warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors
    hq hq₁ hSites j).choose_spec.2.1
  by_cases hSel : ∀ l : RemainingArm (tag).frozen, (tag).selection l = true →
    l.val.1 ∉ deletionOrderedRouteSupport mark[j]
  · have hPart := (st).ae_warmTransportHeldGibbs_partition_pos tag mark[j] hRoot[j] hFrozen[j] v r reg clearance
      cap visitors fill hSel q
    have hLaw := (st).warmTransportOrderedClosedRouteConditional_ae_eq_gibbs tag mark[j] hRoot[j]
      v r reg clearance cap visitors fill hFrozen[j] hSel q
    have hPart' := Measure.ae_smul_measure (ae_restrict_of_ae (s := (B[sites,j])) hPart) ((P[q]) univ)
    have hLaw' := Measure.ae_smul_measure (ae_restrict_of_ae (s := (B[sites,j])) hLaw) ((P[q]) univ)
    rw [← hExterior] at hPart' hLaw'
    filter_upwards [hVersion, hPart', hLaw'] with e he hPos hMeas
    exact ⟨hPos, he.trans hMeas⟩
  · have hEmpty : B[sites,j] = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦
      hSel (warmTransportHeldEvent_selection (st) tag mark[j] hRoot[j] r sites hy)
    simp [hExterior, hEmpty]

end
end BoseEinstein.WholePeriodCanonicalRawBranch
