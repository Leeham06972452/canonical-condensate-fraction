import BoseEinstein.DeletionTransportSubperiodArmLower
import BoseEinstein.OpenArmFreezeCanonicalFactors
import BoseEinstein.DeletionTransportCanonicalBathMatch

/-! # The actual frozen bath of a surviving subperiod arm -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

variable {b : Box} (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (r : ℝ)

private def subperiodBathPieces (d : Fin 2) :
    PhysicalPieces (b := b) F (ConfigurationPath 1 b.side) Unit (fun _ ↦ Unit) :=
  subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) (fun _ _ γ ↦ γ) (fun _ ↦ measurable_snd)

private def subperiodBathReadout (d : Fin 2) (z : FrozenArm F → ConfigurationPath 1 b.side) :
    PhysicalPieces.WholePathReadout (subperiodBathPieces τ σ F d) ((), z) (FrozenArm F) where
  tag i _ := if h : subperiodCanonicalAssignment τ σ d i ∈ F
    then .inr ⟨(subperiodCanonicalAssignment τ σ d i, d), h⟩
    else .inl ⟨(subperiodCanonicalAssignment τ σ d i, d), h⟩
  clock _ _ := ContinuousMap.id _
  frozen := z
  owner_eq i k := by
    by_cases h : subperiodCanonicalAssignment τ σ d i ∈ F <;>
      simp [subperiodBathPieces, subperiodArmPieces, h]
  read_eq i k y := by
    by_cases h : subperiodCanonicalAssignment τ σ d i ∈ F <;>
      simp [subperiodBathPieces, subperiodArmPieces, PhysicalPieces.path, h]

private theorem subperiodBath_liftedFactor_eq (v : Interaction) (d : Fin 2)
    (c : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (z : FrozenArm F → CanonicalSubperiodLift b) (y : RemainingArm F → CanonicalSubperiodLift b) :
    canonicalSubperiodLiftedFactor b v r τ σ F d c z y =
      (subperiodBathPieces τ σ F d).factor subperiodArmInterval v r c
        ((), fun i ↦ openArmPinnedSamplePath b.side r (z i).2) (fun i ↦ openArmPinnedSamplePath b.side r (y i).2) := by
  let read (_ : Fin b.particles × Fin 2) (_ : Unit) (a : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side r a.2
  let P := subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
  let Q := subperiodBathPieces τ σ F d
  let Z (i : FrozenArm F) := openArmPinnedSamplePath b.side r (z i).2
  let Y (i : RemainingArm F) := openArmPinnedSamplePath b.side r (y i).2
  change P.factor subperiodArmInterval v r c ((), z) y = Q.factor subperiodArmInterval v r c ((), Z) Y
  have hPath (i : Fin b.particles) (k : Unit) : P.path i k ((), z) y = Q.path i k ((), Z) Y := by
    by_cases h : subperiodCanonicalAssignment τ σ d i ∈ F <;>
      simp [P, Q, Z, Y, read, subperiodBathPieces, subperiodArmPieces, PhysicalPieces.path, h]
  unfold PhysicalPieces.factor
  apply Finset.prod_congr rfl
  intro e _
  have hOwner : P.comparisonOwner e = Q.comparisonOwner e := rfl
  rw [hOwner]
  by_cases h : Q.comparisonOwner e = c
  · simp only [h, ite_true, PhysicalPieces.comparison, hPath]
  · simp only [h, ite_false]

private theorem subperiodBath_inactive (v : Interaction) (d : Fin 2) (j : RemainingArm F)
    (hd : d ≠ j.val.2) (z : FrozenArm F → CanonicalSubperiodLift b) (y : RemainingArm F → CanonicalSubperiodLift b) :
    canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) z y = 1 := by
  rw [subperiodBath_liftedFactor_eq]
  unfold PhysicalPieces.factor
  apply Finset.prod_eq_one
  intro e _
  have h : (subperiodBathPieces τ σ F d).comparisonOwner e ≠ .inr (.inl j) := by
    simp only [PhysicalPieces.comparisonOwner, subperiodBathPieces, subperiodArmPieces]
    have huv (i : RemainingArm F) (hi : i.val.2 = d) :
        (Sum.inr (Sum.inl i) : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) ≠ .inr (.inl j) := by
      intro he
      have hEq : i = j := Sum.inl.inj (Sum.inr.inj he)
      exact hd (hi.symm.trans (congrArg (fun i : RemainingArm F ↦ i.val.2) hEq))
    split_ifs with hL hR hR
    · simp [openArmCutComparisonOwner]
    · exact huv _ rfl
    · exact huv _ rfl
    · simp only [openArmCutComparisonOwner]
      split_ifs
      · exact huv _ rfl
      · simp
  simp only [h, ite_false]

private theorem subperiodBath_self_empty (d : Fin 2) (j : RemainingArm F)
    (z : FrozenArm F → ConfigurationPath 1 b.side) :
    (subperiodBathReadout τ σ F d z).pairComparisons (.inl j) (.inl j) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have he' : s((subperiodBathReadout τ σ F d z).firstTag e,
      (subperiodBathReadout τ σ F d z).secondTag e) = s(Sum.inl j, Sum.inl j) := by
    simpa only [PhysicalPieces.WholePathReadout.pairComparisons, Finset.mem_filter, Finset.mem_univ,
      true_and] using he
  have h := Sym2.eq_iff.mp he'
  have hTags : (subperiodBathReadout τ σ F d z).firstTag e = .inl j ∧
      (subperiodBathReadout τ σ F d z).secondTag e = .inl j := h.elim id id
  have hFirst : subperiodCanonicalAssignment τ σ d e.1 = j.val.1 := by
    unfold PhysicalPieces.WholePathReadout.firstTag subperiodBathReadout at hTags
    simp only at hTags
    split at hTags
    · exact (Sum.inr_ne_inl hTags.1).elim
    · exact congrArg (fun i : RemainingArm F ↦ i.val.1) (Sum.inl.inj hTags.1)
  have hSecond : subperiodCanonicalAssignment τ σ d e.2.1.val = j.val.1 := by
    have hTag := hTags.2
    unfold PhysicalPieces.WholePathReadout.secondTag subperiodBathReadout at hTag
    simp only at hTag
    split at hTag
    · exact (Sum.inr_ne_inl hTag).elim
    · exact congrArg (fun i : RemainingArm F ↦ i.val.1) (Sum.inl.inj hTag)
  exact e.2.1.property.ne ((subperiodCanonicalAssignment τ σ d).injective (hFirst.trans hSecond.symm))

/-- The recorded frozen partners carry the exact original comparison
clocks, including the orientation selected by their original labels. -/
def canonicalSubperiodBathTimes (z : FrozenArm F → CanonicalSubperiodLift b)
    (j : RemainingArm F) (i : FrozenArm F) : OpenArmComparisonTimes :=
  (subperiodBathReadout τ σ F j.val.2 (fun i ↦ openArmPinnedSamplePath b.side r (z i).2)).comparisonTimes
    subperiodArmInterval r (.inl j) (.inr i)

set_option maxHeartbeats 1000000 in
/-- The actual product of the two half factors of a surviving arm is its
canonical frozen-bath product. The other half has no selected factors and
a single subperiod leg has no self comparison. -/
theorem canonicalSubperiodLiftedFactors_eq_bath (v : Interaction) (j : RemainingArm F)
    (z : FrozenArm F → CanonicalSubperiodLift b) (a : CanonicalSubperiodLift b) :
    canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z (fun _ ↦ a) *
      canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z (fun _ ↦ a) =
    ∏ i : FrozenArm F, ENNReal.ofReal (openArmCanonicalPairWeight b.side v
      (canonicalSubperiodBathTimes τ σ F r z j i).overlap (canonicalSubperiodBathTimes τ σ F r z j i).phase
      (openArmPinnedSamplePath b.side r a.2, openArmPinnedSamplePath b.side r (z i).2)) := by
  have hHalf :
      canonicalSubperiodLiftedFactor b v r τ σ F j.val.2 (.inr (.inl j)) z (fun _ ↦ a) =
        ∏ i : FrozenArm F, ENNReal.ofReal (openArmCanonicalPairWeight b.side v
        (canonicalSubperiodBathTimes τ σ F r z j i).overlap (canonicalSubperiodBathTimes τ σ F r z j i).phase
        (openArmPinnedSamplePath b.side r a.2, openArmPinnedSamplePath b.side r (z i).2)) := by
    rw [subperiodBath_liftedFactor_eq]
    let Z (i : FrozenArm F) := openArmPinnedSamplePath b.side r (z i).2
    let Y (_ : RemainingArm F) := openArmPinnedSamplePath b.side r a.2
    let A := subperiodBathReadout τ σ F j.val.2 Z
    have h := A.factor_individual_eq subperiodArmInterval v r j Y
    have hEmpty := subperiodBath_self_empty τ σ F j.val.2 j Z
    have hOne := A.ofReal_pairWeight_eq_prod_comparisons subperiodArmInterval r v (.inl j) (.inl j) Y
    change A.pairComparisons (.inl j) (.inl j) = ∅ at hEmpty
    simp only [hEmpty, Finset.prod_empty] at hOne
    have hSelf : ENNReal.ofReal (openArmCanonicalPairWeight b.side v
        (A.comparisonTimes subperiodArmInterval r (.inl j) (.inl j)).overlap
        (A.comparisonTimes subperiodArmInterval r (.inl j) (.inl j)).phase (Y j, Y j)) = 1 := hOne
    have h' : (subperiodBathPieces τ σ F j.val.2).factor subperiodArmInterval v r
        (.inr (.inl j)) ((), Z) Y =
        ∏ i : FrozenArm F, ENNReal.ofReal (openArmCanonicalPairWeight b.side v
          (A.comparisonTimes subperiodArmInterval r (.inl j) (.inr i)).overlap
          (A.comparisonTimes subperiodArmInterval r (.inl j) (.inr i)).phase (Y j, A.frozen i)) := by
      simpa only [hSelf, mul_one] using h
    exact h'
  have hd : j.val.2 = 0 ∨ j.val.2 = 1 := by omega
  rcases hd with hd | hd
  · rw [subperiodBath_inactive τ σ F r v 1 j (by rw [hd]; decide), mul_one, ← hd]
    exact hHalf
  · rw [subperiodBath_inactive τ σ F r v 0 j (by rw [hd]; decide), one_mul, ← hd]
    exact hHalf


set_option maxHeartbeats 1200000 in
/-- When the lifted bath record projects to the original frozen paths and
uses their comparison clocks, its torus weight equals the actual product
of both recorded half factors. -/
theorem canonicalSubperiodLiftedFactors_eq_torusBath {J : Type*} [Fintype J]
    (v : Interaction) (j : RemainingArm F) (z : FrozenArm F → CanonicalSubperiodLift b)
    (G : DeletionArmBathGeometry (FrozenArm F) J) (phaseLaw : FrozenArm F → Measure (Time × Time))
    (hFrozen : ∀ i s, openArmPinnedSamplePath b.side r (z i).2 s 0 =
      deletionTerminalArmAnchor b.side (G.lift i s))
    (hOverlap : ∀ i s q, G.overlap i s q ↔ ∃ n,
      (s, q) ∈ (canonicalSubperiodBathTimes τ σ F r z j i).overlap n)
    (hPhase : ∀ i, phaseLaw i = (canonicalSubperiodBathTimes τ σ F r z j i).phase)
    (a x : Point) (T u : ℝ) (good : Set Bridge.Noise) (β : Bridge.Noise) (hβ : β ∈ good) :
    let s : CanonicalSubperiodLift b := (subperiodCanonicalAnchorTag τ σ j.val, a, x, β)
    (G.mesh T u).torusWeight b.side v phaseLaw (fun ω q ↦ leg r a x ω q) G.lift good β =
      canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z (fun _ ↦ s) *
      canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z (fun _ ↦ s) := by
  intro s
  let M : OpenArmCanonicalInteractionData b.side Unit Empty (FrozenArm F) := {
    frozen := fun i ↦ openArmPinnedSamplePath b.side r (z i).2
    bathTimes := fun _ i ↦ canonicalSubperiodBathTimes τ σ F r z j i
    selfTimes := fun _ ↦ canonicalSubperiodMutualTimes r
    good := fun _ ↦ univ
    measurable_good := fun _ ↦ MeasurableSet.univ
    ends := Empty.elim
    edges := ∅
    firstArm := fun e ↦ by cases e
    secondArm := fun e ↦ by cases e
    pairTimes := Empty.elim
  }
  have hM : DeletionCanonicalArmBathMatch M () G true phaseLaw := by
    refine ⟨hFrozen, hOverlap, ?_⟩
    intro i
    rw [hPhase]
    exact (Measure.map_id (μ := (canonicalSubperiodBathTimes τ σ F r z j i).phase)).symm
  let p := canonicalArmEndpoints b.side (deletionTerminalArmAnchor b.side a) true
    (deletionTerminalArmAnchor b.side x)
  have h := hM.torusWeight_eq_canonicalBath v T u r a x good β hβ p (mem_univ _)
  rw [canonicalSubperiodLiftedFactors_eq_bath]
  rw [openArmCanonicalBathWeight, indicator_of_mem (mem_univ _)] at h
  exact h

end
end BoseEinstein
