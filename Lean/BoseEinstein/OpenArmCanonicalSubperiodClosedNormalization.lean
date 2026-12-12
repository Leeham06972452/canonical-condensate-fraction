import BoseEinstein.OpenArmCanonicalSubperiodCellGibbs
import BoseEinstein.OpenArmCanonicalSurvivingDiagonalCount

/-! # Exact mass of the selected closed subperiod augmentation -/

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
local notation "ref" => Measure.prod (canonicalSubperiodFrozenMarkPrior b l hr τ σ F) (volume : Measure U)
local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "model" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "summand" F' => canonicalSubperiodClosedSelectionSummand b v l hr τ σ F' radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "terminal" F' => Set.ofPred (fun p ↦ OpenArmDynamicFreezeGeometry.terminalSet
  (OpenArmSubperiodFreezeData.dynamicGeometry D baseline) Finset.univ (OpenArmSubperiodFreezeData.markPosition D) p = F')
local notation "branch" => canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
local notation "FrozenSets" => Finset.powerset (Finset.univ : Finset Label)

/-- The supported pair-mean estimate on one physical closed branch. -/
def CanonicalSubperiodClosedDeficitAt (ε : ℝ) (p : Obs × U) : Prop :=
  base p ≠ 0 → ∀ e ∈ (model p.1).edges,
    (∫ a, (model p.1).deficit e (fun j ↦ a j.val) ∂(model p.1).sample p.2) ≤ ε

/-- Forgetting the selection in the augmented measure adds precisely the
actual closed selection summands. -/
theorem sum_canonicalSubperiodClosedSelectionSummand_eq_augmentedMarginal (q : ℝ) :
    (∑ s : RemainingArm F → Bool, (summand F) q s) =
      (OpenArmEndpointModel.augmentedExteriorMeasure model ref q base).map (fun p ↦ (p.1, p.2.2)) := by
  classical
  unfold OpenArmEndpointModel.augmentedExteriorMeasure
  have hForget : Measurable (fun p : Obs × ((RemainingArm F → Bool) × U) ↦ (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  rw [Measure.map_finset_sum' hForget.aemeasurable]
  apply Finset.sum_congr rfl
  intro s _
  have hInsert : Measurable (fun p : Obs × U ↦ (p.1, s, p.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  rw [Measure.map_map hForget hInsert]
  exact Measure.map_id.symm

/-- The measured physical terminal projection suffices to identify the
sum over all selections at a fixed terminal frozen set. -/
theorem sum_canonicalSubperiodClosedSelectionSummand_univ_of_marginal (q : ℝ)
    (hMarginal : (OpenArmEndpointModel.augmentedExteriorMeasure model ref q base).map (fun p ↦ (p.1, p.2.2)) =
      ((branch).restrict (terminal F)).map
        (splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F)) :
    (∑ s : RemainingArm F → Bool, (summand F) q s univ) = branch (terminal F) := by
  classical
  have hm := congrArg (fun μ : Measure (Obs × U) ↦ μ univ)
    ((sum_canonicalSubperiodClosedSelectionSummand_eq_augmentedMarginal b v l hr τ σ F
      radius regularity clearance anchorCap visitorCap baseline fill q).trans hMarginal)
  have hRead : Measurable (splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘
      (exposeFrozenArmArray (Ω := SubperiodOuterRecord b) (A := CanonicalSubperiodLift b) F)) :=
    (splitCanonicalSubperiodFrozenMarks b F).measurable.comp
      (measurable_fst.comp (exposeFrozenArmArray F).measurable)
  rw [Measure.finsetSum_apply, Measure.map_apply hRead MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  exact hm

/-- The supported pointwise mean bound supplies the original physical
terminal mass after summing over the selections. -/
theorem sum_canonicalSubperiodClosedSelectionSummand_univ (hl : 0 < l)
    (hRad : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ p, CanonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill ε p) :
    (∑ s : RemainingArm F → Bool, (summand F) q s univ) = branch (terminal F) :=
  sum_canonicalSubperiodClosedSelectionSummand_univ_of_marginal b v l hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill q
    (map_forget_canonicalSubperiodCutoffPositiveRecord b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hl hRad hRange hε hq hq₁ hScale hqSmall
      (fun z u ↦ hMean (z, u)))

omit F in
include fill in
/-- The measurable terminal frozen sets partition the original physical
closed branch at fixed permutations. -/
theorem sum_canonicalSubperiodTerminalMass_eq_branchMass :
    (∑ F' : FrozenSets, branch (terminal F'.val)) = branch univ := by
  classical
  let G := (D).dynamicGeometry baseline
  let E (F' : FrozenSets) : Set (CanonicalSubperiodArmArray b) := terminal F'.val
  have hE (F' : FrozenSets) : MeasurableSet (E F') :=
    G.measurableSet_terminalSet_eq (Finset.mem_powerset.mp F'.property) (D).markPosition
      (D).measurable_markPositions fill
  have hDisjoint : Pairwise (fun F' F'' ↦ Disjoint (E F') (E F'')) := by
    intro F' F'' hne
    apply disjoint_left.mpr
    intro p hp hq
    exact hne (Subtype.ext (hp.symm.trans hq))
  have hCover : (⋃ F', E F') = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⟨G.terminalSet Finset.univ (D).markPosition p,
      Finset.mem_powerset.mpr (G.terminalSet_subset _ _ _)⟩, rfl⟩
  rw [← hCover, measure_iUnion hDisjoint hE, tsum_fintype]

omit τ σ F in
/-- Once the selected sums recover each physical terminal slice, the
normalized mixture over the original cuts has unit mass. -/
theorem canonicalSubperiodClosedSelectionMass_eq_one_of_sliceMass
    (T : Temperature) (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (q : ℝ)
    (hSlice : ∀ (τ σ : Equiv.Perm Label) (F' : FrozenSets),
      (∑ s : RemainingArm F'.val → Bool, canonicalSubperiodClosedSelectionSummand b v l hr τ σ F'.val
        radius regularity clearance anchorCap visitorCap baseline fill q s univ) =
        canonicalSubperiodLiftedBranchMeasure b v l hr τ σ (terminal F'.val)) :
    canonicalSubperiodLiftedNormalization b v T *
      ∑ τ : Equiv.Perm Label, ∑ σ : Equiv.Perm Label, ∑ F' : FrozenSets,
        ∑ s : RemainingArm F'.val → Bool, canonicalSubperiodClosedSelectionSummand b v l hr τ σ F'.val
          radius regularity clearance anchorCap visitorCap baseline fill q s univ = 1 := by
  have hProb := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hElapsed hZ
  simp_rw [hSlice, sum_canonicalSubperiodTerminalMass_eq_branchMass b v l hr _ _ radius regularity
    clearance anchorCap visitorCap baseline fill]
  simpa only [canonicalSubperiodLiftedMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    using hProb.measure_univ

end
end BoseEinstein
