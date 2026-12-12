import BoseEinstein.DeletionTransportTerminalSelectionCoupling

/-! # The physical full-path selection loss from supported deficit bounds -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private canonicalSubperiodLiftedBranchMeasure_isFinite from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

noncomputable section

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "Selection" => (RemainingArm F → Bool)
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "D" => canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
local notation "model" => canonicalSubperiodCutoffEndpointModel b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "base[" l "]" => canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1400000 in
/-- The almost-sure closed deficit bound suffices for an exact full-path
selection coupling with the two-arm recording loss bounded by six times
the selection parameter. -/
theorem exists_canonicalSubperiodPathSelectionCoupling_localLoss_ae
    {l : ℝ} (hl : 0 < l) (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ p ∂(canonicalSubperiodFrozenMarkPrior b l ht τ σ F).prod volume,
      CanonicalSubperiodClosedDeficitAt b v l ht τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill ε p) :
    let prior := (canonicalSubperiodFrozenMarkPrior b l ht τ σ F).prod volume
    let μ := (canonicalSubperiodLiftedBranchMeasure b v l ht τ σ).restrict
      {p | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = F}
    let read := splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F
    ∃ P : Measure (Lift × Selection), MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving (fun p ↦ ((read p.1).1, p.2, (read p.1).2)) P
        (OpenArmEndpointModel.augmentedExteriorMeasure model prior q base[l]) ∧
      ∀ i : Live, (P.restrict {p | p.2 ⟨(i.val, 0), i.property⟩ = true ∨
        p.2 ⟨(i.val, 1), i.property⟩ = true}).map Prod.fst ≤ ENNReal.ofReal (6 * q) • μ := by
  intro prior μ read
  let arm (i : Live) (d : Fin 2) : RemainingArm F := ⟨(i.val, d), i.property⟩
  let B (i : Live) := Finset.univ.filter (fun s : Selection ↦ s (arm i 0) = true ∨ s (arm i 1) = true)
  let Good := {p : Obs × U | CanonicalSubperiodClosedDeficitAt b v l ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill ε p}
  let W := Good.indicator base[l]
  let law := OpenArmEndpointModel.augmentedExteriorMeasure model prior q base[l]
  let forget (p : Obs × (Selection × U)) := (p.1, p.2.2)
  have hGood : MeasurableSet Good := measurableSet_canonicalSubperiodClosedDeficitAt b v l ht τ σ F radius
    regularity clearance anchorCap visitorCap baseline fill ε
  have hW : Measurable W := (measurable_canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill).indicator hGood
  have hAug : OpenArmEndpointModel.augmentedExteriorMeasure model prior q W = law := by
    unfold law OpenArmEndpointModel.augmentedExteriorMeasure
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply withDensity_congr_ae
    filter_upwards [hMean] with p hp
    rw [show W p = base[l] p from indicator_of_mem (show p ∈ Good from hp) _]
  let a (p : Obs × U) (s : Selection) := (model p.1).selectionWeight q s p.2
  have hPoint (p : Obs × U) (hp : W p ≠ 0) := by
    have hG : p ∈ Good := by
      by_contra hn
      exact hp (indicator_of_notMem hn _)
    have hB : base[l] p ≠ 0 := by simpa only [W, indicator_of_mem hG] using hp
    let m := model p.1
    let _ : IsProbabilityMeasure (m.sample p.2) := m.markov.isProbabilityMeasure p.2
    let readArm (j : RemainingArm F) (f : RemainingArm F → CanonicalSubperiodLift b) := f j
    have h₀ (e : CanonicalSubperiodPair.Edge τ σ F) (f : RemainingArm F → CanonicalSubperiodLift b) :
        0 ≤ armDeficit m.ends m.deficit readArm e f := m.deficit_nonneg e _
    have h₁ (e : CanonicalSubperiodPair.Edge τ σ F) (f : RemainingArm F → CanonicalSubperiodLift b) :
        armDeficit m.ends m.deficit readArm e f ≤ 1 := m.deficit_le_one e _
    have hM : ∀ e ∈ m.edges, (∫ a, armDeficit m.ends m.deficit readArm e a ∂m.sample p.2) ≤ ε := hG hB
    exact openArmInteractionExpansion_positive_and_joint_inclusion (μ := m.sample p.2)
      m.ends m.edges (fun e _ ↦ CanonicalSubperiodPair.ends_card τ σ F e) anchorCap
      (canonicalSubperiodCutoffEndpointModel_degree_le b v ht τ σ F radius regularity clearance anchorCap
        visitorCap baseline fill hRadius p.1)
      m.deficit m.measurable_deficit readArm (fun j ↦ measurable_pi_apply j)
      (m.independent p.2) h₀ h₁ hε hq hq₁ hScale hqSmall hM
  have hPos (p : Obs × U) (hp : W p ≠ 0) (s : Selection) : 0 < a p s := by
    unfold a OpenArmEndpointModel.selectionWeight cuttingLabelProbability
    refine mul_pos (Finset.prod_pos fun _ _ ↦ ?_) ((hPoint p hp).2.1 s)
    split
    · exact hq
    · linarith
  have hSingle (p : Obs × U) (hp : W p ≠ 0) (j : RemainingArm F) :
      (∑ s : Selection with s j = true, a p s) ≤ 3 * q * ∑ s, a p s := by
    have hZ : 0 < ∑ s, a p s := Finset.sum_pos (fun s _ ↦ hPos p hp s) Finset.univ_nonempty
    have hBound := (div_le_iff₀ hZ).mp ((hPoint p hp).2.2 {j})
    change (∑ s : Selection, if ∀ k ∈ ({j} : Finset (RemainingArm F)), s k = true
      then a p s else 0) ≤ (3 * q) ^ ({j} : Finset (RemainingArm F)).card * ∑ s, a p s at hBound
    simpa only [Finset.sum_filter, Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] using hBound
  have hRead : Measurable read := (splitCanonicalSubperiodFrozenMarks b F).measurable.comp
    (measurable_fst.comp (exposeFrozenArmArray F).measurable)
  let _ := canonicalSubperiodLiftedBranchMeasure_isFinite b v hl ht τ σ
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((canonicalSubperiodLiftedBranchMeasure b v l ht τ σ).restrict _))
  have hMarginal : law.map forget = μ.map read :=
    map_forget_canonicalSubperiodCutoffPositiveRecord_ae b v l ht τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill hl hRadius hRange hε hq hq₁ hScale hqSmall hMean
  have hComp (i : Live) (C : Set (Obs × U)) (hC : MeasurableSet C) :
      law {p | forget p ∈ C ∧ p.2.1 ∈ B i} ≤ ENNReal.ofReal (6 * q) * (μ.map read) C := by
    have hBound := OpenArmEndpointModel.augmentedExteriorMeasure_pairSelection_apply_le model prior q hq.le W hW
      (measurable_canonicalSubperiodCutoffSelectionWeight b v ht τ σ F radius regularity clearance anchorCap
        visitorCap baseline fill q) (fun p hp s ↦ (hPos p hp s).le) hSingle C hC (arm i 0) (arm i 1)
    rw [hAug] at hBound
    change law {p | forget p ∈ C ∧ (p.2.1 (arm i 0) = true ∨ p.2.1 (arm i 1) = true)} ≤
      ENNReal.ofReal (6 * q) * (law.map forget) C at hBound
    rw [hMarginal] at hBound
    simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hBound
  obtain ⟨P, hFst, hLaw, hDom⟩ := OpenArmEndpointModel.exists_pathSelectionCoupling_of_selection_le
    model prior q base[l] μ hRead B (ENNReal.ofReal (6 * q)) hMarginal hComp
  refine ⟨P, hFst, hLaw, fun i ↦ ?_⟩
  change (P.restrict {p | p.2 (arm i 0) = true ∨ p.2 (arm i 1) = true}).map
    Prod.fst ≤ ENNReal.ofReal (6 * q) • μ
  simpa only [preimage, Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] using hDom i

end
end BoseEinstein
