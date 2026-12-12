import BoseEinstein.DeletionTransportTerminalSelectionCount
import BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

/-! # Local terminal losses under the actual closed cutoff selection -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "D" => canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
local notation "model" => canonicalSubperiodCutoffEndpointModel b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "base[" l "]" => canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill

private def lossArm (i : Live) (d : Fin 2) : RemainingArm F := ⟨(i.val, d), i.property⟩

private theorem notMem_freePairs_iff (e : Obs) (s : RemainingArm F → Bool) (i : Live) :
    i ∉ (model e).freePairs s ↔ s (lossArm b F i 0) = true ∨ s (lossArm b F i 1) = true := by
  change ¬ i ∈ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
    canonicalSubperiodRemainingPair b F j = i → s j = false) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Bool.not_eq_false]
  constructor
  · rintro ⟨j, hPair, hj⟩
    have hEq : j = lossArm b F i j.val.2 := by
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val hPair) rfl
    rw [hEq] at hj
    rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) j.val.2 with h | h
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (h ▸ hj)
  · rintro (h | h)
    · exact ⟨lossArm b F i 0, rfl, h⟩
    · exact ⟨lossArm b F i 1, rfl, h⟩

set_option maxHeartbeats 1500000 in
/-- In each actual frozen branch the positive selection loses at most
six times q of the expected preselection local candidate count. The
right side is read on the original weighted lifted paths of this branch. -/
theorem lintegral_canonicalSubperiodLocalSelectionLoss_le
    {l : ℝ} (hl : 0 < l) (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ z u, base[l] (z, u) ≠ 0 → ∀ e ∈ (model z).edges,
      (∫ a, (model z).deficit e (fun j ↦ a j.val) ∂(model z).sample u) ≤ ε)
    (C : Live → Set (Obs × U)) (hC : ∀ i, MeasurableSet (C i)) :
    let prior := (canonicalSubperiodFrozenMarkPrior b l ht τ σ F).prod volume
    let μ := OpenArmEndpointModel.augmentedExteriorMeasure model prior q base[l]
    let forget (p : Obs × ((RemainingArm F → Bool) × U)) := (p.1, p.2.2)
    let observe := splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F
    let event := {p | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = F}
    (∫⁻ p, ∑ i, {p | forget p ∈ C i ∧ i ∉ (model p.1).freePairs p.2.1}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ) ≤
      ENNReal.ofReal (6 * q) * ∫⁻ p, (∑ i, (C i).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (observe p)) ∂(canonicalSubperiodLiftedBranchMeasure b v l ht τ σ).restrict event := by
  intro prior μ forget observe event
  let a (p : Obs × U) (s : RemainingArm F → Bool) := (model p.1).selectionWeight q s p.2
  have hPoint (p : Obs × U) (hB : base[l] p ≠ 0) := by
    let m := model p.1
    let _ : IsProbabilityMeasure (m.sample p.2) := m.markov.isProbabilityMeasure p.2
    let read (j : RemainingArm F) (f : RemainingArm F → CanonicalSubperiodLift b) := f j
    have h₀ (e : CanonicalSubperiodPair.Edge τ σ F) (f : RemainingArm F → CanonicalSubperiodLift b) :
        0 ≤ armDeficit m.ends m.deficit read e f := m.deficit_nonneg e _
    have h₁ (e : CanonicalSubperiodPair.Edge τ σ F) (f : RemainingArm F → CanonicalSubperiodLift b) :
        armDeficit m.ends m.deficit read e f ≤ 1 := m.deficit_le_one e _
    have hMean' : ∀ e ∈ m.edges, (∫ a, armDeficit m.ends m.deficit read e a ∂m.sample p.2) ≤ ε :=
      hMean p.1 p.2 hB
    exact openArmInteractionExpansion_positive_and_joint_inclusion (μ := m.sample p.2)
      m.ends m.edges (fun e _ ↦ CanonicalSubperiodPair.ends_card τ σ F e) anchorCap
      (canonicalSubperiodCutoffEndpointModel_degree_le b v ht τ σ F radius regularity clearance anchorCap
        visitorCap baseline fill hRadius p.1)
      m.deficit m.measurable_deficit read (fun j ↦ measurable_pi_apply j)
      (m.independent p.2) h₀ h₁ hε hq hq₁ hScale hqSmall hMean'
  have hW (p : Obs × U) (hB : base[l] p ≠ 0) (s : RemainingArm F → Bool) : 0 < a p s := by
    unfold a OpenArmEndpointModel.selectionWeight cuttingLabelProbability
    refine mul_pos (Finset.prod_pos fun _ _ ↦ ?_) ((hPoint p hB).2.1 s)
    split
    · exact hq
    · linarith
  have hSingle (p : Obs × U) (hB : base[l] p ≠ 0) (j : RemainingArm F) :
      (∑ s : RemainingArm F → Bool with s j = true, a p s) ≤
        3 * q * ∑ s, a p s := by
    have hZ : 0 < ∑ s, a p s := Finset.sum_pos (fun s _ ↦ hW p hB s) Finset.univ_nonempty
    have hBound := (div_le_iff₀ hZ).mp ((hPoint p hB).2.2 {j})
    change (∑ s : RemainingArm F → Bool, if ∀ k ∈ ({j} : Finset (RemainingArm F)), s k = true
      then a p s else 0) ≤ (3 * q) ^ ({j} : Finset (RemainingArm F)).card * ∑ s, a p s at hBound
    simpa only [Finset.sum_filter, Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] using hBound
  have hBound := OpenArmEndpointModel.lintegral_augmentedExteriorMeasure_pairSelectionCount_le model prior
    q hq.le base[l] (measurable_canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity
      clearance anchorCap visitorCap baseline fill)
    (measurable_canonicalSubperiodCutoffSelectionWeight b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q) (fun p hB s ↦ (hW p hB s).le) hSingle C hC (lossArm b F)
  have hEq (i : Live) : {p | forget p ∈ C i ∧ i ∉ (model p.1).freePairs p.2.1} =
      {p | forget p ∈ C i ∧ (p.2.1 (lossArm b F i 0) = true ∨ p.2.1 (lossArm b F i 1) = true)} := by
    ext p
    exact and_congr_right (fun _ ↦ notMem_freePairs_iff b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill p.1 p.2.1 i)
  have hMarg : μ.map forget = ((canonicalSubperiodLiftedBranchMeasure b v l ht τ σ).restrict event).map observe :=
    map_forget_canonicalSubperiodCutoffPositiveRecord b v ht τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill hl hRadius hRange hε hq hq₁ hScale hqSmall hMean
  have hObs : Measurable observe := (splitCanonicalSubperiodFrozenMarks b F).measurable.comp
    (measurable_fst.comp (exposeFrozenArmArray F).measurable)
  have hCount : Measurable (fun p : Obs × U ↦ ∑ i, (C i).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hC i)
  change (∫⁻ p, ∑ i, {p | forget p ∈ C i ∧ i ∉ (model p.1).freePairs p.2.1}.indicator
    (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ) ≤ _
  simp_rw [hEq]
  exact hBound.trans_eq (congrArg (ENNReal.ofReal (6 * q) * ·) (by rw [hMarg, lintegral_map hCount hObs]))

end
end BoseEinstein
