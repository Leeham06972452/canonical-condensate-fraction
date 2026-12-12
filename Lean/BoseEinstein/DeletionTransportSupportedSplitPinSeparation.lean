import BoseEinstein.DeletionTransportSubperiodDiagonalMesh
import BoseEinstein.OpenArmSplitSubperiodPositiveBranch

/-! # Physical pin separation on the positive split base -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Arm" => SubperiodSplitArm b
local notation "base" => subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "geom" => fun x y ↦ subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "tested" => fun x y ↦ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity
  clearance anchorCap visitorCap baseline Finset.univ fill
local notation "cut" => subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap
local notation "model" => subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance anchorCap
  visitorCap baseline fill

set_option maxHeartbeats 1000000 in
/-- On the support where the measured positive split base is nonzero,
the recorded positions pass the physical validity test and each local
tested arm law has nonzero mass. -/
theorem subperiodSplitPositiveBranchBase_nonzero_valid_arms (hRoot : root ∉ F)
    (x y : X) (z : Z) (hBase : base hRoot x y z ≠ 0) :
    let D := (geom) x y
    z ∈ (D.dynamicGeometry baseline).validRecords Finset.univ F D.markPosition fill ∧
      ∀ i, (tested x y) z i univ ≠ 0 := by
  intro D
  have hEq := subperiodSplitPositiveBranchBase_eq_actual b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot x y z
  constructor
  · by_contra h
    apply hBase
    rw [hEq, indicator_of_notMem h, zero_mul]
  · intro i h
    have hProd : (∏ j, (tested x y) z j univ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h
    apply hBase
    rw [hEq, hProd, mul_zero]

set_option maxHeartbeats 1000000 in
private theorem subperiodSplitTestedArm_faces_observed (x y : X) (z : Z)
    (j : RemainingArm F) (hMass : (tested x y) z j univ ≠ 0) :
    let D := (geom) x y
    ∃ a : Arm, FitsAnchor D τ σ F z.1 j a ∧
      a ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j := by
  intro D
  let K := subperiodSplitLiftedKernel b hr root τ σ x y j.val z.1
  let T := (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j
  have hT : MeasurableSet T := measurable_prodMk_left (x := z)
    ((D.dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed
      Finset.univ F D.markPosition D.measurable_markPositions fill j)
  have hFit : ∀ᵐ a ∂K, FitsAnchor D τ σ F z.1 j a :=
    fitsAnchor_splitSubperiod_ae b τ σ F hr radius regularity clearance anchorCap visitorCap root x y z.1 j
  have hFitR : ∀ᵐ a ∂K.restrict T, FitsAnchor D τ σ F z.1 j a :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hFit
  have hAC : (tested x y) z j ≪ K.restrict T := withDensity_absolutelyContinuous _ _
  have : NeBot (ae ((tested x y) z j)) := ae_neBot.mpr fun h ↦ hMass (by simp only [h, Measure.coe_zero, Pi.zero_apply])
  have hSupport : ∀ᵐ a ∂(tested x y) z j, FitsAnchor D τ σ F z.1 j a ∧ a ∈ T :=
    hAC.ae_le (hFitR.and (ae_restrict_mem hT))
  exact hSupport.exists

set_option maxHeartbeats 1500000 in
/-- A positive split fibre separates the measured anchor pins and mark
pins at each physical same-half comparison. The anchor statement comes
from the actual survivor test and the mark statement from record validity. -/
theorem subperiodSplitPositiveBranchBase_pin_separated (hRoot : root ∉ F)
    (x y : X) (z : Z) (hBase : base hRoot x y z ≠ 0) (e : Edge τ σ F) :
    let pin (i : RemainingArm F) := subperiodSplitArmPins b root τ σ x y i.val z.1
    ∀ a, clearance < torusDistance b.side (subperiodBufferPosition (pin (left τ σ F e)) a)
      (subperiodBufferPosition (pin (right τ σ F e)) a) := by
  intro pin a
  let L := left τ σ F e
  let R := right τ σ F e
  let D := (geom) x y
  let E := D.markPosition z.1
  let C := (D.dynamicGeometry baseline).recordedContext z.1 F E fill z.2
  let record := splitArmRecord F E z.2 (fun _ ↦ fill)
  obtain ⟨hValid, hMass⟩ := subperiodSplitPositiveBranchBase_nonzero_valid_arms
    b root v l hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot x y z hBase
  have hSide : L.val.2 = R.val.2 := (left_same_half τ σ F e).trans (right_same_half τ σ F e).symm
  have hMark : L.val.1 ≠ R.val.1 := by
    intro h
    exact left_ne_right τ σ F e (Subtype.ext (Prod.ext h hSide))
  have hPin (i : RemainingArm F) : (pin i).1 0 = observedAnchor D τ σ F z.1 i ∧ (pin i).2 0 = E i.val.1 i.val.2 := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    exact ⟨rfl, rfl⟩
  cases a
  · obtain ⟨lift, hFit, hAllowed⟩ := subperiodSplitTestedArm_faces_observed b root v hr τ σ F radius regularity
      clearance anchorCap visitorCap baseline fill x y z L (hMass L)
    let rightTag := subperiodCanonicalAnchorTag τ σ R.val
    let rightVertex : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles) := .inl rightTag
    have hVertex : rightVertex ∈ C.originalAnchors :=
      Finset.mem_map.mpr ⟨rightTag, Finset.mem_univ _, rfl⟩
    have hTag : lift.1 ≠ rightTag := by
      rw [hFit.1]
      intro h
      have hh := congrArg Prod.fst h
      change (subperiodCanonicalAssignment τ σ L.val.2).symm L.val.1 =
        (subperiodCanonicalAssignment τ σ R.val.2).symm R.val.1 at hh
      rw [← hSide] at hh
      exact hMark ((subperiodCanonicalAssignment τ σ L.val.2).symm.injective hh)
    have hBad : ¬ C.initialArmBad (lift, E L.val.1 L.val.2) :=
      (hAllowed (Finset.mem_univ _)).1
    simp only [subperiodBufferPosition, Bool.false_eq_true, ite_false]
    apply lt_of_not_ge
    intro hNear
    apply hBad
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rightVertex, hVertex, ?_⟩)))
    change ((Sum.inl lift.1 : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)) ≠ rightVertex ∧
      (if lift.1.2 = 0 then (0 : Fin 3) else 2) = (if rightTag.2 = 0 then 0 else 2)) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side lift) (observedAnchor D τ σ F z.1 R) ≤ clearance
    refine ⟨⟨fun h ↦ hTag (Sum.inl.inj h), ?_⟩, ?_⟩
    · rw [hFit.1]
      change (if L.val.2 = 0 then (0 : Fin 3) else 2) = (if R.val.2 = 0 then 0 else 2)
      rw [hSide]
    · rwa [hFit.2, ← (hPin L).1, ← (hPin R).1]
  · have hEndSep : C.EndsSeparated Finset.univ F record E := hValid.2
    have h := hEndSep L.val.1 (Finset.mem_univ _) L.property R.val.1 (Finset.mem_univ _) hMark.symm
      L.val.2 R.val.2
    rw [ite_eq_right R.property] at h
    change clearance < torusDistance b.side ((pin L).2 0) ((pin R).2 0)
    rw [(hPin L).2, (hPin R).2]
    exact lt_of_not_ge h

end
end BoseEinstein
