import BoseEinstein.OpenArmCanonicalSubperiodClosedNormalizationAE
import BoseEinstein.OpenArmCanonicalSubperiodDeletionProjection
import BoseEinstein.DeletionTransportSupportedSplitObservedBath

/-! # Closed normalization from the observed split deficit estimate -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal MeasureTheory

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Label" => Fin b.particles
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "X" => Torus b.side
local notation "ref" => Measure.prod (canonicalSubperiodFrozenMarkPrior b l hr τ σ F) (volume : Measure U)
local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "model" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "deficitAt" => CanonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1100000 in
private theorem canonicalSubperiodClosedDeficitAt_of_diagonal (root : Label) (hRoot : root ∉ F)
    (x : X) (z : SubperiodSplitFrozenArray b root F) (ε : ℝ)
    (h : subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot x x z ≠ 0 →
      ∀ e ∈ subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap z,
        (∫ a, CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ a j.val)
          ∂(subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill z).sample
            (subperiodSplitObservedEndpoints b root F x x z)) ≤ ε) :
    deficitAt ε (splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)) := by
  let q := (subperiodDiagonalClosedRecord b root x z.1, z.2)
  let p := splitCanonicalSubperiodFrozenMarks b F q
  let J := subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap z
  intro hBase e he
  have hWeight := subperiodSplitPositiveBranchBase_diagonal_eq_closed b root v l hr τ σ F hRoot
    radius regularity clearance anchorCap visitorCap baseline fill x z
  have hEdge : (model p.1).edges = J := by
    change canonicalSubperiodClosedCutoffEdges b (r := r) τ σ F radius regularity
      clearance anchorCap visitorCap p.1 = J
    rw [← cutoffEdges_canonicalSubperiodRecord_eq b (r := r) τ σ F radius regularity
      clearance anchorCap visitorCap p.1 p.2, show (splitCanonicalSubperiodFrozenMarks b F).symm p = q
        from (splitCanonicalSubperiodFrozenMarks b F).symm_apply_apply _]
    unfold J subperiodSplitObservedCutoff
    ext k
    rw [CanonicalSubperiodPair.mem_cutoffEdges, CanonicalSubperiodPair.mem_cutoffEdges]
    rfl
  have hSample := subperiodSplitEndpointModel_diagonal_sample_eq b root v hr τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill J z x hRoot
  change (subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill z).sample (subperiodSplitObservedEndpoints b root F x x z) =
      (model p.1).sample p.2 at hSample
  have heJ : e ∈ J := by rwa [← hEdge]
  have hMean := h (hWeight ▸ hBase) e heJ
  change (∫ a, CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ a j.val) ∂(model p.1).sample p.2) ≤ ε
  rwa [hSample] at hMean

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Read one unfrozen mark as the split root, move its volume coordinate
outside the frozen reference, and transfer the almost-sure estimate on
each diagonal kernel fibre. -/
theorem canonicalSubperiodClosedDeficitAt_ae_of_split (hl : 0 < l) (ε : ℝ)
    (hSplit : ∀ (root : Label) (hRoot : root ∉ F) (x : X),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x) :
    ∀ᵐ p ∂ref, deficitAt ε p := by
  classical
  by_cases hAll : F = Finset.univ
  · filter_upwards with p
    intro _ e _
    have hMem (i : Label) : i ∈ F := by rw [hAll]; exact Finset.mem_univ i
    exact ((CanonicalSubperiodPair.left τ σ F e).property (hMem _)).elim
  have hSome : ∃ root : Label, root ∉ F := by
    by_contra! hNone
    exact hAll (Finset.eq_univ_of_forall hNone)
  obtain ⟨root, hRoot⟩ := hSome
  let μ := canonicalSubperiodFrozenMarkPrior b l hr τ σ F
  let κ := μ.prod (volume : Measure (UnfrozenBathPositions b root F))
  let ω := (volume : Measure X)
  let E := splitCanonicalSubperiodRootBath b root F hRoot
  let R := splitSubperiodSplitFrozenMarks b root F hRoot
  have hν : IsFiniteMeasure (subperiodMarkExteriorPrior b l) := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure μ := by unfold μ canonicalSubperiodFrozenMarkPrior; infer_instance
  have : IsFiniteMeasure κ := by unfold κ; infer_instance
  have hGood := measurableSet_canonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill ε
  have hDiag (x : X) : ∀ᵐ z ∂subperiodSplitFrozenReference b root l hr τ σ F 0 0,
      deficitAt ε (splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)) := by
    have hx : ∀ᵐ z ∂subperiodSplitFrozenReference b root l hr τ σ F 0 0,
        subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
          anchorCap visitorCap baseline fill hRoot x x z ≠ 0 →
        ∀ e ∈ subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap z,
          (∫ a, CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ a j.val)
            ∂(subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill z).sample
              (subperiodSplitObservedEndpoints b root F x x z)) ≤ ε := hSplit root hRoot x
    exact hx.mono fun z hz ↦ canonicalSubperiodClosedDeficitAt_of_diagonal b v l hr τ σ F
      radius regularity clearance anchorCap visitorCap baseline fill root hRoot x z ε hz
  have hR : MeasurePreserving R (subperiodSplitFrozenReference b root l hr τ σ F 0 0) κ :=
    measurePreserving_splitSubperiodSplitFrozenMarks b root F hRoot τ σ 0 0 hl hr
  have hSec (x : X) : ∀ᵐ p ∂κ, deficitAt ε (E.symm (p, x)) := by
    filter_upwards [(hR.symm R).quasiMeasurePreserving.ae (hDiag x)] with p hp
    let z := R.symm p
    have he := splitCanonicalSubperiodRootBath_diagonal b root F hRoot x z
    change E (splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)) = (R z, x) at he
    rw [show R z = p from R.apply_symm_apply p] at he
    rwa [E.symm_apply_eq.mpr he.symm]
  have hMeas : MeasurableSet {p | deficitAt ε (E.symm p)} := E.symm.measurable hGood
  have hProd : ∀ᵐ p ∂κ.prod ω, deficitAt ε (E.symm p) :=
    (Measure.ae_prod_iff_ae_ae hMeas).mpr
      ((Measure.ae_ae_comm hMeas).mpr (Filter.Eventually.of_forall hSec))
  have hE : MeasurePreserving E ref (κ.prod ω) := measurePreserving_splitCanonicalSubperiodRootBath b root F hRoot μ
  filter_upwards [hE.quasiMeasurePreserving.ae hProd] with p hp
  simpa only [MeasurableEquiv.symm_apply_apply] using hp

omit τ σ F in
/-- The observed split comparisons on the diagonal suffice for unit
mass of the complete selected closed mixture. -/
theorem canonicalSubperiodClosedSelectionMass_eq_one_of_splitDeficit
    (T : Temperature) (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (τ σ : Equiv.Perm Label) (F : Finset Label) (root : Label) (hRoot : root ∉ F) (x : X),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x) :
    canonicalSubperiodLiftedNormalization b v T *
      ∑ τ : Equiv.Perm Label, ∑ σ : Equiv.Perm Label, ∑ F' : (Finset.univ : Finset Label).powerset,
        ∑ s : RemainingArm F'.val → Bool, canonicalSubperiodClosedSelectionSummand b v l hr τ σ F'.val
          radius regularity clearance anchorCap visitorCap baseline fill q s univ = 1 := by
  apply canonicalSubperiodClosedSelectionMass_eq_one_of_sliceMass b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl hElapsed hZ q
  intro τ σ F'
  exact sum_canonicalSubperiodClosedSelectionSummand_univ_ae b v l hr τ σ F'.val
    radius regularity clearance anchorCap visitorCap baseline fill hl hRad hRange hε hq hq₁ hScale hqSmall
    (canonicalSubperiodClosedDeficitAt_ae_of_split b v l hr τ σ F'.val radius regularity clearance
      anchorCap visitorCap baseline fill hl ε (hSplit τ σ F'.val))

omit b v l hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill in
/-- The actual closed selected augmentation has exactly unit mass
under the same numerical observed-bath bounds used for the split law. -/
theorem exists_canonicalSubperiodClosedSelectionMass_eq_one_of_observedBath :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ}
      (_hl : 0 < l) (hr : 0 < r) (_hElapsed : l + r = T.val⁻¹ / 2)
      (_hZ : 0 < interactionPartitionFunction b v T)
      (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
      (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
      (fill : CanonicalSubperiodLift b) {period timeScale ε q : ℝ},
      0 < timeScale → r ≤ timeScale * radius ^ 2 → 2 * r < period →
      confinementRange v ≤ radius →
      2 * (31 * radius) ≤ b.side.val / 2 →
      10 * radius + subperiodObservedFrozenBound r regularity radius ≤ b.side.val / 2 →
      0 < regularity → regularity ≤ 1 → 2 * regularity ^ (1 / 4 : ℝ) < r →
      6 * radius * regularity ^ (1 / 4 : ℝ) ≤ r * (regularity ^ (1 / 16 : ℝ) / 20) →
      6 * radius * regularity ^ (7 / 4 : ℝ) ≤ r * (regularity ^ (4 / 5 : ℝ) / 2) →
      confinementRange v ≤ regularity ^ (4 / 5 : ℝ) →
      confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance / 2 →
      ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
        1 - (M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss r regularity +
          DeletionArmBathGeometry.bathLoss r visitorCap regularity) →
      0 < ε → 0 < q → q ≤ 1 / 2 → ε ≤ q ^ (4 * (anchorCap + 1)) →
      2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3 →
      (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) ≤ ε →
      canonicalSubperiodLiftedNormalization b v T *
        ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
          ∑ F' : (Finset.univ : Finset (Fin b.particles)).powerset,
            ∑ s : RemainingArm F'.val → Bool, canonicalSubperiodClosedSelectionSummand b v l hr τ σ F'.val
              radius regularity clearance anchorCap visitorCap baseline fill q s univ = 1 := by
  obtain ⟨c, M, hc, hM, hObserved⟩ := exists_subperiodSplitDeficitBoundAE_of_observedBath
  refine ⟨c, M, hc, hM, ?_⟩
  intro b v T l r hl hr hElapsed hZ radius regularity clearance anchorCap visitorCap baseline fill
    period timeScale ε q hScale hTime hPeriod hRangeChart hBox hRoom hu hu₁ hBuffer
    hDrift₁ hDrift₂ hRange hSep hBudget hε hq hq₁ hExp hqSmall hSmall
  apply canonicalSubperiodClosedSelectionMass_eq_one_of_splitDeficit b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl hElapsed hZ hRangeChart
    ((confinementRange_pos v).le.trans hRangeChart) hε hq hq₁ hExp hqSmall
  intro τ σ F root hRoot x
  exact hObserved b root v hl hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot x x
    hScale hTime hPeriod hRangeChart hBox hRoom hu hu₁ hBuffer hDrift₁ hDrift₂ hRange hSep hBudget hSmall

end
end BoseEinstein
