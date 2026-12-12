import BoseEinstein.OpenArmCanonicalFrozenEndpointLaw
import BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion

/-! # The actual closed terminal law before and after positive selection -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (S F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

/-- At the closed cut, compare each surviving eligible mark with every
other initially eligible mark. -/
def canonicalSubperiodMarkSeparation :
    Set (SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F) :=
  {p | let x := (splitConfinedGroups (fun _ : Fin b.particles ↦ Torus b.side) F).symm (p.2, p.1.1.2)
       ∀ i ∈ S \ F, ∀ j ∈ S, j ≠ i → clearance < torusDistance b.side (x i) (x j)}

/-- Exterior and frozen contributions of a terminal record. Only the
replayed history on the frozen list is tested here. -/
def canonicalSubperiodFrozenRecordWeight : SubperiodFrozenMarkExterior b F → ℝ≥0∞ :=
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let G := D.dynamicGeometry baseline
  let z (e : SubperiodFrozenMarkExterior b F) := canonicalSubperiodArmRecord b F (e, 0)
  {e | z e ∈ G.validRecords F F D.markPosition fill}.indicator (fun e ↦
    canonicalSubperiodFrozenHeat b l r τ σ F e.1 *
      (interactionPathWeight b v l (subperiodHalfAt e.1.1.2 0).2 *
        interactionPathWeight b v l (subperiodHalfAt e.1.1.2 1).2) *
      (canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inl ()) e.2 (fun _ ↦ fill) *
        canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inl ()) e.2 (fun _ ↦ fill)))

/-- The base of the endpoint expansion is the random record weight,
the cut exclusion, and the actual product of individually accepted arm factors. -/
def canonicalSubperiodPhysicalEndpointBase :
    SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F → ℝ≥0∞ :=
  fun p ↦ canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill p.1 *
    (canonicalSubperiodMarkSeparation b S F clearance).indicator (fun p ↦
      ∏ j : RemainingArm F, canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j (p.1, p.2 (canonicalSubperiodRemainingPair b F j))) p

set_option maxHeartbeats 2400000 in
/-- The actual physical closed terminal measure on the random frozen
record and unfrozen positions is the endpoint model's interacting law. -/
theorem map_restrict_canonicalSubperiodDynamicFreeze_accepted_mark_model
    {l : ℝ} (hl : 0 < l) (hFS : F ⊆ S) :
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let assign := subperiodCanonicalAssignment τ σ
    let κ := canonicalSubperiodLiftKernel b hr τ σ
    let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : CanonicalSubperiodLift b) :=
      openArmPinnedSamplePath b.side r a.2
    let W (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → CanonicalSubperiodLift b)) :=
      subperiodOuterHeat b l r τ σ p.1 * subperiodFreezeWeight assign read (subperiodOuterExterior b) v l r p
    let ν := subperiodOuterRecordLaw b l
    let split := splitCanonicalSubperiodFrozenMarks b F
    let base := canonicalSubperiodPhysicalEndpointBase b v l hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill
    let m := canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill
    (((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict {p | G.terminalSet S D.markPosition p = F}).map
        (split ∘ Prod.fst ∘ exposeFrozenArmArray F) =
      ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume).withDensity
        (fun p ↦ base p * ENNReal.ofReal ((m p.1).interactionWeight p.2)) := by
  intro D G assign κ read W ν split base m
  rw [map_restrict_canonicalSubperiodDynamicFreeze_marks b v hl hr τ σ radius regularity clearance
    anchorCap visitorCap baseline fill hFS]
  congr 1
  funext p
  let z := split.symm p
  let z₀ := split.symm (p.1, 0)
  let valid := G.validRecords S F D.markPosition fill
  let valid₀ := G.validRecords F F D.markPosition fill
  let sep := canonicalSubperiodMarkSeparation b S F clearance
  have hMark (u : UnfrozenMarkPositions b F) (i : F) :
      (split.symm (p.1, u)).1.1.2 i.val = p.1.1.2 i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (p.1.1.2, u) i.val = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  let d := splitArmRecord F (D.markPosition z.1) p.1.2 (fun _ ↦ fill)
  let d₀ := splitArmRecord F (D.markPosition z₀.1) p.1.2 (fun _ ↦ fill)
  have hF (i : Fin b.particles) (hi : i ∈ F) (s : Fin 2) :
      D.markPosition z.1 i s = D.markPosition z₀.1 i s :=
    (hMark p.2 ⟨i, hi⟩).trans (hMark 0 ⟨i, hi⟩).symm
  have hHistory : (G.rules z.1).final F d = (G.rules z₀.1).final F d₀ :=
    D.frozenHistory_on_recorded_congr baseline F fill (ω := z.1) (ω' := z₀.1) (fun _ ↦ rfl) hF p.1.2 F.card
  have hValid₀ : z₀ ∈ valid₀ ↔ (G.rules z₀.1).final F d₀ = F := by
    have he := canonicalSubperiod_validRecords_iff_history_and_separation b r radius regularity clearance
      anchorCap visitorCap baseline F F fill z₀
    change z₀ ∈ valid₀ ↔ (G.rules z₀.1).final F d₀ = F ∧ _ at he
    simpa only [Finset.sdiff_self, Finset.notMem_empty, false_implies, implies_true, and_true] using he
  have hValid : z ∈ valid ↔ z₀ ∈ valid₀ ∧ p ∈ sep := by
    have he := canonicalSubperiod_validRecords_iff_history_and_separation b r radius regularity clearance
      anchorCap visitorCap baseline S F fill z
    change z ∈ valid ↔ (G.rules z.1).final F d = F ∧ p ∈ sep at he
    rw [he, hHistory, ← hValid₀]
  let outer := interactionPathWeight b v l (subperiodOuterExterior b z.1 0) *
    interactionPathWeight b v l (subperiodOuterExterior b z.1 1)
  let frozen := canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inl ()) p.1.2 (fun _ ↦ fill) *
    canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inl ()) p.1.2 (fun _ ↦ fill)
  let h (j : RemainingArm F) := canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val
      (p.2 (canonicalSubperiodRemainingPair b F j))
  let f (j : RemainingArm F) := canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j (p.1, p.2 (canonicalSubperiodRemainingPair b F j))
  simp_rw [canonicalSubperiodLiftedFactor_eq b v r τ σ F]
  let μ := Measure.pi (fun j : RemainingArm F ↦ κ j.val z.1)
  let raw (j : RemainingArm F) (a : CanonicalSubperiodLift b) :=
    canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) p.1.2 (fun _ ↦ a) *
      canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) p.1.2 (fun _ ↦ a)
  let L (a : RemainingArm F → CanonicalSubperiodLift b) :=
    (∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inr k)) p.1.2 a) *
      ∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inr k)) p.1.2 a
  let J := ∫⁻ a, (univ.pi (G.allowedArms S F D.markPosition fill z)).indicator
    (fun y ↦ (∏ j, raw j (y j)) * L y) a ∂μ
  let J' := ENNReal.ofReal ((m p.1).interactionWeight p.2)
  have hMoment : (∏ j, h j) * J = (∏ j, f j) * J' :=
    canonicalSubperiodEndpointModel_terminal_moment b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill p.1 p.2
  let H := canonicalSubperiodFrozenHeat b l r τ σ F p.1.1
  let R : Set (SubperiodFrozenMarkExterior b F) :=
    {e | canonicalSubperiodArmRecord b F (e, 0) ∈ valid₀}
  have hR : p.1 ∈ R ↔ z₀ ∈ valid₀ := Iff.rfl
  let b₀ (e : SubperiodFrozenMarkExterior b F) :=
    canonicalSubperiodFrozenHeat b l r τ σ F e.1 *
      (interactionPathWeight b v l (subperiodHalfAt e.1.1.2 0).2 *
        interactionPathWeight b v l (subperiodHalfAt e.1.1.2 1).2) *
      (canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inl ()) e.2 (fun _ ↦ fill) *
        canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inl ()) e.2 (fun _ ↦ fill))
  have hBase : base p = R.indicator b₀ p.1 * sep.indicator (fun p ↦
      ∏ j : RemainingArm F, canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j (p.1, p.2 (canonicalSubperiodRemainingPair b F j))) p := rfl
  change valid.indicator (fun z' ↦
      (subperiodOuterHeat b l r τ σ z'.1 *
        (interactionPathWeight b v l (subperiodOuterExterior b z'.1 0) *
          interactionPathWeight b v l (subperiodOuterExterior b z'.1 1)) *
        (canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inl ()) z'.2 (fun _ ↦ fill) *
          canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inl ()) z'.2 (fun _ ↦ fill))) *
        ∫⁻ a, (univ.pi (G.allowedArms S F D.markPosition fill z')).indicator (fun y ↦
          (∏ j : RemainingArm F,
            canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z'.2 (fun _ ↦ y j) *
            canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z'.2 (fun _ ↦ y j)) *
          ((∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inr k)) z'.2 y) *
            ∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inr k)) z'.2 y)) a
          ∂(Measure.pi (fun j : RemainingArm F ↦ κ j.val z'.1))) z = base p * J'
  by_cases h₀ : z₀ ∈ valid₀
  · by_cases hs : p ∈ sep
    · rw [indicator_of_mem (hValid.mpr ⟨h₀, hs⟩)]
      have hHeat : subperiodOuterHeat b l r τ σ z.1 = H * ∏ j, h j :=
        subperiodOuterHeat_eq_frozen_mul_arms b l r τ σ F p.1.1 p.2
      change subperiodOuterHeat b l r τ σ z.1 * outer * frozen * J = base p * J'
      rw [hHeat, show base p = H * outer * frozen * (∏ j, f j) by
        rw [hBase, indicator_of_mem hs, indicator_of_mem (hR.mpr h₀)]
        rfl]
      calc
        _ = (H * outer * frozen) * ((∏ j, h j) * J) := by ac_rfl
        _ = _ := by rw [hMoment, ← mul_assoc]
    · rw [indicator_of_notMem (fun hV ↦ hs (hValid.mp hV).2)]
      rw [hBase, indicator_of_notMem hs, mul_zero, zero_mul]
  · rw [indicator_of_notMem (fun hV ↦ h₀ (hValid.mp hV).1)]
    rw [hBase, indicator_of_notMem (fun hp ↦ h₀ (hR.mp hp)), zero_mul, zero_mul]

set_option maxHeartbeats 1200000 in
/-- On the closed terminal branch the positive selection is an actual
augmentation of the frozen exterior and mark law. Its deficit hypothesis
is required only at admissible endpoints of positive base weight. -/
theorem map_forget_canonicalSubperiodPositiveRecord
    {l : ℝ} (hl : 0 < l) (hFS : F ⊆ S) (Δ : ℕ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3) :
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let assign := subperiodCanonicalAssignment τ σ
    let κ := canonicalSubperiodLiftKernel b hr τ σ
    let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : CanonicalSubperiodLift b) :=
      openArmPinnedSamplePath b.side r a.2
    let W (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → CanonicalSubperiodLift b)) :=
      subperiodOuterHeat b l r τ σ p.1 * subperiodFreezeWeight assign read (subperiodOuterExterior b) v l r p
    let ν := subperiodOuterRecordLaw b l
    let split := splitCanonicalSubperiodFrozenMarks b F
    let base := canonicalSubperiodPhysicalEndpointBase b v l hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill
    let m := canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill
    Measurable base →
    (∀ z a, ((m z).edges.filter fun e ↦ a ∈ (m z).ends e).card ≤ Δ) →
    (∀ z u, base (z, u) ≠ 0 → ∀ e ∈ (m z).edges,
      (∫ a, (m z).deficit e (fun j ↦ a j.val) ∂(m z).sample u) ≤ ε) →
    (OpenArmEndpointModel.augmentedExteriorMeasure m ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume)
      q base).map (fun p ↦ (p.1, p.2.2)) =
    (((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict {p | G.terminalSet S D.markPosition p = F}).map
      (split ∘ Prod.fst ∘ exposeFrozenArmArray F) := by
  intro D G assign κ read W ν split base m hBase hDegree hMean
  rw [map_restrict_canonicalSubperiodDynamicFreeze_accepted_mark_model b v hr τ σ S F radius regularity
    clearance anchorCap visitorCap baseline fill hl hFS]
  exact OpenArmEndpointModel.augmentedExteriorMeasure_map_forget m _
    base hBase
    Δ (fun _ e _ ↦ CanonicalSubperiodPair.ends_card τ σ F e) hDegree hε hq hq₁ hScale hqSmall
    (measurable_canonicalSubperiodSelectionWeight b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill q) hMean

end
end BoseEinstein
