import BoseEinstein.OpenArmCanonicalSubperiodClosedNormalization

/-! # Almost-sure normalization on the observed closed reference -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal MeasureTheory

noncomputable section

open private canonicalSubperiod_cutoff_base_mul_interaction_eq
  from BoseEinstein.OpenArmCanonicalSubperiodCutoffPositiveLaw

section Exterior

variable {Z I X V E : Type*} [MeasurableSpace Z] [MeasurableSpace X] [Fintype V] [DecidableEq V]
  [DecidableEq E] {A : V → Type*} [∀ j, MeasurableSpace (A j)]

/-- An almost-sure supported deficit estimate is sufficient for the
same positive expansion identity on the exterior reference. -/
theorem OpenArmEndpointModel.augmentedExteriorMeasure_map_forget_ae
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X)))
    (base : Z × (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (Δ : ℕ) (hEnds : ∀ z e, e ∈ (m z).edges → ((m z).ends e).card = 2)
    (hDegree : ∀ z a, ((m z).edges.filter fun e ↦ a ∈ (m z).ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hSel : ∀ s, Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (hGood : MeasurableSet {p | base p ≠ 0 → ∀ e ∈ (m p.1).edges,
      (∫ a, (m p.1).deficit e (fun j ↦ a j.val) ∂(m p.1).sample p.2) ≤ ε})
    (hMean : ∀ᵐ p ∂ν, base p ≠ 0 → ∀ e ∈ (m p.1).edges,
      (∫ a, (m p.1).deficit e (fun j ↦ a j.val) ∂(m p.1).sample p.2) ≤ ε) :
    (OpenArmEndpointModel.augmentedExteriorMeasure m ν q base).map (fun p ↦ (p.1, p.2.2)) =
      ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((m p.1).interactionWeight p.2)) := by
  classical
  let S := {p | base p ≠ 0 → ∀ e ∈ (m p.1).edges,
    (∫ a, (m p.1).deficit e (fun j ↦ a j.val) ∂(m p.1).sample p.2) ≤ ε}
  let supported := S.indicator base
  have hEq : supported =ᵐ[ν] base := hMean.mono fun p hp ↦ indicator_of_mem (show p ∈ S from hp) _
  have hAug : OpenArmEndpointModel.augmentedExteriorMeasure m ν q base =
      OpenArmEndpointModel.augmentedExteriorMeasure m ν q supported := by
    unfold OpenArmEndpointModel.augmentedExteriorMeasure
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    exact withDensity_congr_ae (hEq.symm.mono fun p hp ↦ congrArg (fun x ↦ x * _) hp)
  rw [hAug, OpenArmEndpointModel.augmentedExteriorMeasure_map_forget m ν supported (hBase.indicator hGood)
    Δ hEnds hDegree hε hq hq₁ hScale hqSmall hSel]
  · exact withDensity_congr_ae (hEq.mono fun p hp ↦ congrArg (fun x ↦ x * _) hp)
  · intro z u hSupport
    have hp : (z, u) ∈ S := by
      by_contra hn
      exact hSupport (indicator_of_notMem hn _)
    exact hp (by simpa only [supported, indicator_of_mem hp] using hSupport)

end Exterior

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Label" => Fin b.particles
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "ref" => Measure.prod (canonicalSubperiodFrozenMarkPrior b l hr τ σ F) (volume : Measure U)
local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "model" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "branch" => canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
local notation "deficitAt" => CanonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1100000 in
theorem measurableSet_canonicalSubperiodClosedDeficitAt (ε : ℝ) :
    MeasurableSet {p : Obs × U | deficitAt ε p} := by
  classical
  let E := CanonicalSubperiodPair.Edge τ σ F
  let obs (p : Obs × U) := (canonicalSubperiodArmRecord b F (p.1, 0)).1
  let κ := canonicalSubperiodJointSample b v hr τ σ Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill
  let d (e : E) (a : RemainingArm F → CanonicalSubperiodLift b) :=
    CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ a j.val)
  let m (e : E) (p : Obs × U) := ∫ a, d e a ∂κ p
  let edge (e : E) : Set (Obs × U) := {p | e ∈ (model p.1).edges}
  have hObs : Measurable obs := (measurable_canonicalSubperiodArmRecord b F).fst.comp
    (measurable_fst.prodMk measurable_const)
  have hEdge (e : E) : MeasurableSet (edge e) :=
    hObs (CanonicalSubperiodPair.measurableSet_mem_cutoffEdges D τ σ F e)
  have hMean (e : E) : Measurable (m e) := by
    have hD : Measurable (d e) := (CanonicalSubperiodPair.measurable_deficit τ σ F v r e).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
    exact ((hD.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hEq : {p : Obs × U | deficitAt ε p} = {p | base p = 0} ∪
      ⋂ e : E, (edge e)ᶜ ∪ {p | m e p ≤ ε} := by
    ext p
    simp only [Set.mem_union, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, edge]
    change (base p ≠ 0 → ∀ e ∈ (model p.1).edges, m e p ≤ ε) ↔ _
    constructor
    · intro h
      by_cases hb : base p = 0
      · exact Or.inl hb
      · right
        intro e
        by_cases he : e ∈ (model p.1).edges
        · exact Or.inr (h hb e he)
        · exact Or.inl he
    · rintro (hb | h) hn e he
      · exact (hn hb).elim
      · exact (h e).resolve_left (not_not_intro he)
  rw [hEq]
  apply (measurableSet_eq_fun (measurable_canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ
    F radius regularity clearance anchorCap visitorCap baseline fill) measurable_const).union
  exact MeasurableSet.iInter fun e ↦ (hEdge e).compl.union (measurableSet_le (hMean e) measurable_const)

/-- The almost-sure closed estimate identifies the actual terminal
slice after forgetting the selection. -/
theorem map_forget_canonicalSubperiodCutoffPositiveRecord_ae (hl : 0 < l)
    (hRad : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ p ∂ref, deficitAt ε p) :
    (OpenArmEndpointModel.augmentedExteriorMeasure model ref q base).map (fun p ↦ (p.1, p.2.2)) =
      ((branch).restrict {p | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = F}).map
        (splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F) := by
  rw [show ((branch).restrict {p | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = F}).map
      (splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F) = _ from
      map_restrict_canonicalSubperiodDynamicFreeze_accepted_mark_model b v hr τ σ Finset.univ F radius
        regularity clearance anchorCap visitorCap baseline fill hl (Finset.subset_univ F)]
  rw [OpenArmEndpointModel.augmentedExteriorMeasure_map_forget_ae model ref base
    (measurable_canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill) anchorCap (fun _ e _ ↦ CanonicalSubperiodPair.ends_card τ σ F e)
    (canonicalSubperiodCutoffEndpointModel_degree_le b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRad) hε hq hq₁ hScale hqSmall
    (measurable_canonicalSubperiodCutoffSelectionWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q)
    (measurableSet_canonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill ε) hMean]
  congr 1
  funext p
  exact (canonicalSubperiod_cutoff_base_mul_interaction_eq b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill l hRange p.1 p.2).symm

/-- The sum of the physical selected masses on one closed frozen set. -/
theorem sum_canonicalSubperiodClosedSelectionSummand_univ_ae (hl : 0 < l)
    (hRad : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ p ∂ref, deficitAt ε p) :
    (∑ s : RemainingArm F → Bool, canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity
      clearance anchorCap visitorCap baseline fill q s univ) =
        branch {p | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = F} :=
  sum_canonicalSubperiodClosedSelectionSummand_univ_of_marginal b v l hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill q
    (map_forget_canonicalSubperiodCutoffPositiveRecord_ae b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hl hRad hRange hε hq hq₁ hScale hqSmall hMean)

end
end BoseEinstein
