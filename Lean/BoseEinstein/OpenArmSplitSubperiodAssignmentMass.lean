import BoseEinstein.OpenArmSplitSubperiodAssignmentWeights
import Mathlib.Analysis.MeanInequalities

/-! # Masses of the physical split permutation fibres -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext Set
open OAI.HardSphere
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (τ σ : Equiv.Perm (Fin b.particles))
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "V" => RemainingArm F
local notation "ν" => fun a c ↦ subperiodSplitFrozenReference b root l hr a c F 0 0
local notation "ω" => fun a c ↦ subperiodSplitPositiveBranchWeight b root v l hr a c F radius regularity
  clearance anchorCap visitorCap baseline fill hRoot
local notation "fibre" => subperiodSplitPositiveFibreWeight b root v l hr τ σ F hRoot radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "positiveLaw" => subperiodSplitPositiveBranchMeasure b root v l hr τ σ F radius
  regularity clearance anchorCap visitorCap baseline fill hRoot
local notation "base" => subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill hRoot
local notation "model" => subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

private def splitDeficitBoundAt (ε : ℝ) (x y : X) (z : Z) : Prop :=
  base x y z ≠ 0 → ∀ e ∈ (model z).edges,
    (∫ a, (model z).deficit e (fun j ↦ a j.val) ∂(model z).sample
      (subperiodSplitObservedEndpoints b root F x y z)) ≤ ε

/-- A supported cutoff-mean estimate on the actual split data. -/
def SubperiodSplitDeficitBound (ε : ℝ) (x y : X) : Prop :=
  ∀ z : Z, splitDeficitBoundAt b root v l hr τ σ F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill ε x y z

/-- The supported pair-mean estimate under the common frozen reference. -/
def SubperiodSplitDeficitBoundAE (ε : ℝ) (x y : X) : Prop :=
  ∀ᵐ z ∂(ν τ σ), splitDeficitBoundAt b root v l hr τ σ F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill ε x y z

theorem SubperiodSplitDeficitBound.ae {ε : ℝ} {x y : X}
    (h : SubperiodSplitDeficitBound b root v l hr τ σ F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill ε x y) :
    SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill ε x y :=
  Filter.Eventually.of_forall h

/-- Forgetting the selection gives the physical marginal on the frozen
split array. The comparison depends only on this measured identity. -/
def SubperiodSplitPositiveBranchProjects (q : ℝ) (x y : X) : Prop :=
  let G := (subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
  ((positiveLaw q x y).map Prod.snd) =
    ((subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill).map Prod.fst)

/-- Integrating the exposed selection weights gives the physical slice
mass whenever the measured frozen marginal agrees. -/
theorem sum_lintegral_subperiodSplitPositiveBranchWeight_eq_sliceMass_of_marginal
    (q : ℝ) (x y : X)
    (h : SubperiodSplitPositiveBranchProjects b root v l hr τ σ F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill q x y) :
    let G := (subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
    (∑ s : V → Bool, ∫⁻ z, (ω τ σ) q s x y z ∂(ν τ σ)) =
      subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill univ := by
  intro G
  change ((positiveLaw q x y).map Prod.snd) =
    ((subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill).map Prod.fst) at h
  have hMass := congrArg (fun μ : Measure Z ↦ μ univ) h
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hMass
  rw [← hMass]
  rw [subperiodSplitPositiveBranchMeasure, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro s _
  have hs : Measurable (fun z : Z ↦ (s, z)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hs MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Integrating the exposed selection weights and summing over all
selections gives the original physical split slice mass. -/
theorem sum_lintegral_subperiodSplitPositiveBranchWeight_eq_sliceMass
    (hl : 0 < l) (x y : X) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : SubperiodSplitDeficitBound b root v l hr τ σ F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill ε x y) :
    let G := (subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
    (∑ s : V → Bool, ∫⁻ z, (ω τ σ) q s x y z ∂(ν τ σ)) =
      subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill univ :=
  sum_lintegral_subperiodSplitPositiveBranchWeight_eq_sliceMass_of_marginal b root v l hr τ σ F hRoot
    radius regularity clearance anchorCap visitorCap baseline fill q x y
    (map_forget_subperiodSplitPositiveBranchMeasure b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hl hRoot x y hRange hRad hε hq hq₁ hScale hqSmall hMean)

include hRoot in
/-- The frozen reference in a fibre agrees with its recorded representative. -/
theorem subperiodSplitFrozenReference_eq_fibre (hl : 0 < l) (D : Finset (Fin b.particles)) (hFD : F ⊆ D)
    (a : CanonicalAssignmentFibre D τ) (c : CanonicalAssignmentFibre D σ) :
    (ν a.val c.val) = ν τ σ := by
  have hRecorded (d : Fin 2) (i : Fin b.particles) (hi : i ∈ F) :
      (subperiodCanonicalAssignment a.val c.val d).symm i =
        (subperiodCanonicalAssignment τ σ d).symm i := by
    fin_cases d
    · exact a.property i (hFD hi)
    · exact c.property i (hFD hi)
  exact subperiodSplitFrozenPrior_relink b a.val c.val τ σ F hRecorded root 0 0 0 0 hl hr hRoot

theorem measurable_subperiodSplitPositiveFibreWeight (D : Finset (Fin b.particles))
    (q : ℝ) (s : V → Bool) (x y : X) :
    Measurable (fibre D q s x y) := by
  unfold subperiodSplitPositiveFibreWeight
  exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun c _ ↦
    measurable_subperiodSplitPositiveBranchWeight b root v l hr a.val c.val F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot q s x y

/-- The mass in the common reference is the sum of the original branch
masses with the specified recorded anchors. -/
theorem lintegral_subperiodSplitPositiveFibreWeight_eq_sum (hl : 0 < l) (D : Finset (Fin b.particles))
    (hFD : F ⊆ D) (q : ℝ) (s : V → Bool) (x y : X) :
    (∫⁻ z, fibre D q s x y z ∂(ν τ σ)) =
      ∑ a : CanonicalAssignmentFibre D τ, ∑ c : CanonicalAssignmentFibre D σ,
        ∫⁻ z, (ω a.val c.val) q s x y z ∂(ν a.val c.val) := by
  have hMeas (a : CanonicalAssignmentFibre D τ) (c : CanonicalAssignmentFibre D σ) :
      Measurable ((ω a.val c.val) q s x y) :=
    measurable_subperiodSplitPositiveBranchWeight b root v l hr a.val c.val F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot q s x y
  unfold subperiodSplitPositiveFibreWeight
  rw [lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_sum _ fun c _ ↦ hMeas a c)]
  apply Finset.sum_congr rfl
  intro a _
  rw [lintegral_finsetSum _ (fun c _ ↦ hMeas a c)]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [subperiodSplitFrozenReference_eq_fibre b root l hr τ σ F hRoot hl D hFD a c]

private theorem rpow_half_mul_le_arithmeticMean (a c : ℝ≥0∞) :
    (a * c) ^ (1 / 2 : ℝ) ≤ (2 : ℝ≥0∞)⁻¹ * (a + c) := by
  have hTwo : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := ENNReal.young_inequality (a ^ (1 / 2 : ℝ)) (c ^ (1 / 2 : ℝ)) hTwo
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h
  norm_num at h
  simp only [div_eq_mul_inv, mul_add] at h ⊢
  exact h.trans_eq (by ac_rfl)

/-- The physical diagonal affinity of a recorded/free fibre is bounded
by the mean of the two crossed physical masses. -/
theorem lintegral_subperiodSplitPositiveFibreWeight_affinity_le
    (D : Finset (Fin b.particles)) (hFD : F ⊆ D) (hRootD : root ∉ D)
    (q : ℝ) (s : V → Bool) (hIn : ∀ j, s j = true → j.val.1 ∈ D) (x y : X) :
    (∫⁻ z, (fibre D q s x x z * fibre D q s y y z) ^ (1 / 2 : ℝ) ∂(ν τ σ)) ≤
      (2 : ℝ≥0∞)⁻¹ * ((∫⁻ z, fibre D q s x y z ∂(ν τ σ)) + ∫⁻ z, fibre D q s y x z ∂(ν τ σ)) := by
  rw [lintegral_subperiodSplitPositiveFibreWeight_affinity_eq b root v l hr τ σ F hRoot
    radius regularity clearance anchorCap visitorCap baseline fill D hFD hRootD q s hIn x y]
  have hXY := measurable_subperiodSplitPositiveFibreWeight b root v l hr τ σ F hRoot radius regularity
    clearance anchorCap visitorCap baseline fill D q s x y
  have hYX := measurable_subperiodSplitPositiveFibreWeight b root v l hr τ σ F hRoot radius regularity
    clearance anchorCap visitorCap baseline fill D q s y x
  calc
    _ ≤ ∫⁻ z, (2 : ℝ≥0∞)⁻¹ * (fibre D q s x y z + fibre D q s y x z) ∂(ν τ σ) :=
      lintegral_mono fun _ ↦ rpow_half_mul_le_arithmeticMean _ _
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ z, fibre D q s x y z + fibre D q s y x z ∂(ν τ σ) :=
      lintegral_const_mul _ (hXY.add hYX)
    _ = _ := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) (lintegral_add_left hXY _)

end
end BoseEinstein
