import BoseEinstein.OpenArmSplitSubperiodEndpointModel
import BoseEinstein.OpenArmSupportedSelection

/-! # The actual positive expansion of a split subperiod branch -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private measurable_subperiodSplitFrozenInteraction subperiodSplitSurvivorKernel_isFinite
  from BoseEinstein.OpenArmSplitSubperiodCommonRemainder
open private splitVariableReference splitVariableArmWeight measurable_splitVariableArmWeight
  splitWeightedArmMass_eq_tested from BoseEinstein.OpenArmSplitSubperiodEndpointModel
open private weightedArmMass from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Arm" => SubperiodSplitArm b
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Live" => RemainingArm F → Arm
local notation "Index" => SubperiodSplitEndpointIndex root F

/-- Normalize one free arm at its actual anchor and its own mark position. -/
def subperiodSplitArmFreeHeat (z : SubperiodSplitRecord b root) (j : Fin b.particles × Fin 2) (t : X) : ℝ≥0∞ :=
  freeTorusHeatKernel b.side r ((subperiodHalfAt z.2 j.2).1 ((subperiodCanonicalAssignment τ σ j.2).symm j.1)) t

local notation "armHeat" => subperiodSplitArmFreeHeat b root (r := r) τ σ

/-- The short exterior heat and frozen-arm heat only see the recorded
pins. A surviving distinguished root does not occur in this product. -/
def subperiodSplitFrozenHeat (hRoot : root ∉ F) (z : SubperiodSplitRecord b root) : ℝ≥0∞ :=
  (bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.1.1) *
    bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.2.1)) *
      ∏ j : FrozenArm F, armHeat z j.val (z.1.2 ⟨j.val.1, fun h ↦ hRoot (h ▸ j.property)⟩)

/-- Split normalization into the frozen heat and the independent free
heat of every surviving arm, with separate pins for the root's two sides. -/
theorem subperiodSplitHeat_eq_frozen_mul_live (hRoot : root ∉ F) (x y : X) (z : SubperiodSplitRecord b root) :
    subperiodSplitHeat b root τ σ x y l r z = subperiodSplitFrozenHeat b root l (r := r) τ σ F hRoot z *
      ∏ j : RemainingArm F, armHeat z j.val (subperiodSplitMarkPosition b root x y z j.val.1 j.val.2) := by
  let h (j : Fin b.particles × Fin 2) := armHeat z j (subperiodSplitMarkPosition b root x y z j.1 j.2)
  have hHalf (d : Fin 2) :
      bridgeEndpointKernel b r (fun _ ↦ 1) ((subperiodHalfAt z.2 d).1,
        relabelConfiguration b (subperiodCanonicalAssignment τ σ d)
          ((splitRootConfiguration b root).symm (subperiodHalfAt (x, y) d, z.1.2))) =
      ∏ i : Fin b.particles, h (i, d) := by
    rw [bridgeEndpointKernel_const_one_eq_prod, ← Equiv.prod_comp (subperiodCanonicalAssignment τ σ d).symm]
    simp only [h, subperiodSplitArmFreeHeat, subperiodSplitMarkPosition, relabelConfiguration_apply,
      Equiv.apply_symm_apply]
  have hProd : (∏ j, h j) = (∏ i : Fin b.particles, h (i, 0)) * ∏ i : Fin b.particles, h (i, 1) := by
    rw [← Equiv.prod_comp (Equiv.prodComm (Fin 2) (Fin b.particles)), Fintype.prod_prod_type, Fin.prod_univ_two]
    rfl
  have hSplit : (∏ j, h j) = (∏ j : FrozenArm F, h j.val) * ∏ j : RemainingArm F, h j.val :=
    (Fintype.prod_subtype_mul_prod_subtype (fun j : Fin b.particles × Fin 2 ↦ j.1 ∈ F) h).symm
  have hFrozen (j : FrozenArm F) : h j.val =
      armHeat z j.val (z.1.2 ⟨j.val.1, fun e ↦ hRoot (e ▸ j.property)⟩) :=
    congrArg (armHeat z j.val) (subperiodSplitMarkPosition_bath b root x y z
      ⟨j.val.1, fun e ↦ hRoot (e ▸ j.property)⟩ j.val.2)
  let K₀ := bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.1.1)
  let K₁ := bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.2.1)
  change (K₀ * _) * (K₁ * _) = _
  have h₀ := hHalf 0
  have h₁ := hHalf 1
  change bridgeEndpointKernel b r (fun _ ↦ 1) (z.2.1.1,
      relabelConfiguration b τ ((splitRootConfiguration b root).symm (x, z.1.2))) = _ at h₀
  change bridgeEndpointKernel b r (fun _ ↦ 1) (z.2.2.1,
      relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, z.1.2))) = _ at h₁
  change (K₀ * bridgeEndpointKernel b r (fun _ ↦ 1) (z.2.1.1,
      relabelConfiguration b τ ((splitRootConfiguration b root).symm (x, z.1.2)))) *
    (K₁ * bridgeEndpointKernel b r (fun _ ↦ 1) (z.2.2.1,
      relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, z.1.2)))) = _
  rw [h₀, h₁]
  calc
    _ = (K₀ * K₁) * (∏ j, h j) := by rw [hProd]; ac_rfl
    _ = _ := by
      rw [hSplit, ← mul_assoc]
      simp only [hFrozen, subperiodSplitFrozenHeat, K₀, K₁]
      rfl

local notation "freezeData" => fun x y ↦ subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "tested" => fun x y ↦ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
  anchorCap visitorCap baseline Finset.univ fill
local notation "survivor" => fun x y ↦ subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
  anchorCap visitorCap baseline Finset.univ fill
local notation "reference" => subperiodSplitFrozenReference b root l hr τ σ F
local notation "frozenInteraction" => subperiodSplitFrozenInteraction b root r fill τ σ v l

/-- The two independent masks in the split branch are the exact original
mark clearance tests at the two distinct root endpoints. -/
def subperiodSplitRootMask (z : SubperiodSplitRecord b root) (t : X) : ℝ≥0∞ :=
  if subperiodSplitRootClearance b root Finset.univ clearance z t then 1 else 0

/-- The contribution of one live arm, including its heat normalization
and its tested weighted bridge mass. -/
def subperiodSplitObservedArmFactor (x y : X) (z : Z) (j : RemainingArm F) : ℝ≥0∞ :=
  armHeat z.1 j.val (subperiodSplitMarkPosition b root x y z.1 j.val.1 j.val.2) * (tested x y) z j univ

local notation "armFactor" => subperiodSplitObservedArmFactor b root v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The base of the actual split selection weight. Each unfrozen arm
contributes its free heat times its own tested one-arm mass. -/
def subperiodSplitPositiveBranchBase (hRoot : root ∉ F) (x y : X) (z : Z) : ℝ≥0∞ :=
  (if subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline fill Finset.univ F z then
    subperiodSplitFrozenHeat b root l (r := r) τ σ F hRoot z.1 * frozenInteraction z else 0) *
    (subperiodSplitRootMask b root clearance z.1 x * subperiodSplitRootMask b root clearance z.1 y) *
      ∏ j : RemainingArm F, armFactor x y z j

local notation "base" => subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The physical valid-record heat multiplied by the tested survivor mass
has precisely the factorized base used in the split endpoint expansion. -/
theorem subperiodSplitPositiveBranchBase_eq_actual (hRoot : root ∉ F) (x y : X) (z : Z) :
    let D := freezeData x y
    let G := D.dynamicGeometry baseline
    base hRoot x y z = (G.validRecords Finset.univ F D.markPosition fill).indicator
      (fun q ↦ subperiodSplitHeat b root τ σ x y l r q.1 * frozenInteraction q) z * ∏ j, (tested x y) z j univ := by
  intro D G
  let C := subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline fill Finset.univ F z
  let CX := subperiodSplitRootClearance b root Finset.univ clearance z.1 x
  let CY := subperiodSplitRootClearance b root Finset.univ clearance z.1 y
  let V := G.validRecords Finset.univ F D.markPosition fill
  have hV : z ∈ V ↔ C ∧ CX ∧ CY := subperiodSplit_validRecords_iff_common b root r radius regularity clearance
    anchorCap visitorCap baseline fill x y (Finset.mem_univ root) hRoot z
  unfold subperiodSplitPositiveBranchBase subperiodSplitObservedArmFactor subperiodSplitRootMask
  change ((if C then _ else 0) * ((if CX then 1 else 0) * (if CY then 1 else 0)) * _) =
    V.indicator _ z * _
  by_cases h : C ∧ CX ∧ CY
  · rw [ite_eq_left h.1, ite_eq_left h.2.1, ite_eq_left h.2.2, one_mul, mul_one,
      indicator_of_mem (hV.mpr h), subperiodSplitHeat_eq_frozen_mul_live b root l τ σ F hRoot,
      Finset.prod_mul_distrib]
    ac_rfl
  · rw [indicator_of_notMem (fun hV' ↦ h (hV.mp hV')), zero_mul]
    by_cases hc : C
    · by_cases hx : CX
      · simp only [ite_eq_right (fun hy ↦ h ⟨hc, hx, hy⟩), mul_zero, zero_mul]
      · simp only [ite_eq_right hx, zero_mul, mul_zero]
    · simp only [ite_eq_right hc, zero_mul]

theorem measurable_subperiodSplitTestedArmMass (x y : X) (j : RemainingArm F) :
    Measurable (fun z : Z ↦ (tested x y) z j univ) := by
  let K := splitVariableReference b root hr τ σ F j
  let w := splitVariableArmWeight b root v (r := r) τ σ Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill j
  have hw : Measurable w := measurable_splitVariableArmWeight b root v (r := r) τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill j
  have hM : Measurable (weightedArmMass K w) := hw.lintegral_kernel_prod_right'
  have hEq : (fun z : Z ↦ (tested x y) z j univ) = fun z ↦ weightedArmMass K w ((x, y), z) :=
    funext fun z ↦ (splitWeightedArmMass_eq_tested b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j x y z).symm
  rw [hEq]
  exact hM.comp (measurable_const.prodMk measurable_id)

theorem measurable_subperiodSplitPositiveBranchBase (hRoot : root ∉ F) (x y : X) :
    Measurable (base hRoot x y) := by
  let D := freezeData x y
  let G := D.dynamicGeometry baseline
  let V := G.validRecords Finset.univ F D.markPosition fill
  have hV : MeasurableSet V := G.measurableSet_recordedSectionValid Finset.univ F D.markPosition
    D.measurable_markPositions fill
  have hH : Measurable (fun z : Z ↦ subperiodSplitHeat b root τ σ x y l r z.1 * frozenInteraction z) :=
    ((measurable_subperiodSplitHeat b root τ σ x y l r).comp measurable_fst).mul
      (measurable_subperiodSplitFrozenInteraction b root v l τ σ F fill)
  have hM : Measurable (fun z : Z ↦ ∏ j, (tested x y) z j univ) :=
    Finset.measurable_prod _ fun j _ ↦ measurable_subperiodSplitTestedArmMass b root v hr τ σ F
      radius regularity clearance anchorCap visitorCap baseline fill x y j
  rw [show base hRoot x y = (fun z ↦ V.indicator
    (fun q ↦ subperiodSplitHeat b root τ σ x y l r q.1 * frozenInteraction q) z * ∏ j, (tested x y) z j univ) from
    funext (subperiodSplitPositiveBranchBase_eq_actual b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot x y)]
  exact (hH.indicator hV).mul hM

local notation "model" => subperiodSplitEndpointModel b root v hr τ σ Finset.univ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "observed" => subperiodSplitObservedEndpoints b root F

/-- The cutoff graph depends on the observed anchors, so one common graph
can be used at all pairs of split endpoints. -/
def subperiodSplitObservedCutoff (z : Z) : Finset (CanonicalSubperiodPair.Edge τ σ F) :=
  CanonicalSubperiodPair.cutoffEdges (freezeData 0 0) τ σ F z.1

local notation "cutoff" => subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance
  anchorCap visitorCap

theorem subperiodSplitObservedCutoff_eq (z : Z) (x y : X) :
    CanonicalSubperiodPair.cutoffEdges (freezeData x y) τ σ F z.1 = cutoff z := rfl

theorem measurable_subperiodSplitObservedEndpoints (x y : X) :
    Measurable (observed x y : Z → Index → X) := by
  apply measurable_pi_iff.mpr
  intro j
  cases j with
  | inl i =>
      change Measurable (fun z : Z ↦ z.1.1.2 ⟨i.val, i.property.2⟩)
      have hb : Measurable (fun z : Z ↦ z.1.1.2) := measurable_fst.fst.snd
      exact (measurable_pi_apply ⟨i.val, i.property.2⟩).comp hb
  | inr d => exact measurable_const

/-- Project the actual split-open slice onto its record. Its density on
the common reference is the physical base times the normalized cutoff moment. -/
theorem map_subperiodSplitSliceLaw_fst_cutoffModel (hl : 0 < l) (hRoot : root ∉ F) (x y : X)
    (hRange : confinementRange v ≤ radius) :
    let D := freezeData x y
    let G := D.dynamicGeometry baseline
    (subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill).map Prod.fst =
      (reference 0 0).withDensity (fun z ↦ base hRoot x y z *
        ENNReal.ofReal ((model (cutoff z) z).interactionWeight (observed x y z))) := by
  intro D G
  let V := G.validRecords Finset.univ F D.markPosition fill
  let H (z : Z) := subperiodSplitHeat b root τ σ x y l r z.1 * frozenInteraction z
  let J (p : Z × Live) := subperiodSplitMutualDensity root v r τ σ F p.1 p.2
  let K := survivor x y
  let μ := reference x y
  have hS := subperiodSplitSliceLaw_eq_withDensity_pairProduct root v r τ σ F l hr x y radius regularity clearance
    anchorCap visitorCap baseline Finset.univ fill
  have hSlice : subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill =
      ((((μ.restrict V).withDensity H) ⊗ₘ K).withDensity J) := by
    refine hS.trans (congrArg (((μ.restrict V).withDensity H) ⊗ₘ K).withDensity ?_)
    exact funext fun p ↦ (subperiodSplitMutualDensity_eq_pairProduct root v r τ σ F p.1 p.2).symm
  have hV : MeasurableSet V := G.measurableSet_recordedSectionValid Finset.univ F D.markPosition
    D.measurable_markPositions fill
  have hH : Measurable H := ((measurable_subperiodSplitHeat b root τ σ x y l r).comp measurable_fst).mul
    (measurable_subperiodSplitFrozenInteraction b root v l τ σ F fill)
  have hJ : Measurable J := measurable_subperiodSplitMutualDensity root v r τ σ F
  have : IsFiniteKernel K := subperiodSplitSurvivorKernel_isFinite b root v hr τ σ Finset.univ F radius regularity
    clearance anchorCap visitorCap baseline fill x y
  have hI : Measurable (fun z ↦ ∫⁻ a, J (z, a) ∂K z) := hJ.lintegral_kernel_prod_right'
  have : IsFiniteMeasure (subperiodSplitRecordLaw b root τ σ x y l) :=
    subperiodSplitRecordLaw_isFinite b root τ σ x y hl
  have : IsFiniteMeasure μ := by unfold μ subperiodSplitFrozenReference; infer_instance
  have : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_of_le μ Measure.restrict_le_self
  have : SigmaFinite (μ.restrict V) := IsFiniteMeasure.toSigmaFinite _
  have : SFinite (μ.restrict V) := instSFiniteOfSigmaFinite
  have : SFinite ((μ.restrict V).withDensity H) := Measure.withDensity.instSFinite
  rw [hSlice, ← subperiodSplitFrozenReference_eq b root l hr τ σ F hl hRoot x y 0 0]
  ext E hE
  have hPre : Prod.fst ⁻¹' E = E ×ˢ (univ : Set Live) := by ext p; simp
  rw [Measure.map_apply measurable_fst hE, hPre, withDensity_apply _ (hE.prod MeasurableSet.univ),
    Measure.setLIntegral_compProd hJ hE MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← withDensity_indicator hV,
    setLIntegral_withDensity_eq_setLIntegral_mul μ (hH.indicator hV) hI hE, withDensity_apply _ hE]
  apply lintegral_congr
  intro z
  have hMoment := subperiodSplitEndpointModel_cutoff_moment b root v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill z x y hRoot hRange
  change (∫⁻ a, J (z, a) ∂K z) = (∏ j, (tested x y) z j univ) *
    ENNReal.ofReal ((model (cutoff z) z).interactionWeight (observed x y z)) at hMoment
  have hBase : base hRoot x y z = V.indicator H z * ∏ j, (tested x y) z j univ :=
    subperiodSplitPositiveBranchBase_eq_actual b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot x y z
  change V.indicator H z * (∫⁻ a, J (z, a) ∂K z) = _
  rw [hMoment, hBase, mul_assoc]

/-- The normalized endpoint model on the common observed cutoff graph. -/
def subperiodSplitCutoffModel (z : Z) :
    OpenArmEndpointModel Index X (RemainingArm F) (CanonicalSubperiodPair.Edge τ σ F) (fun _ ↦ Arm) :=
  model (cutoff z) z

local notation "cutModel" => subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- One positive summand, with all exterior, free-heat, exclusion and
interaction factors from the actual split subperiod branch. -/
def subperiodSplitPositiveBranchWeight (hRoot : root ∉ F) (q : ℝ) (s : RemainingArm F → Bool)
    (x y : X) (z : Z) : ℝ≥0∞ :=
  base hRoot x y z * ENNReal.ofReal ((cutModel z).selectionWeight q s (observed x y z))

local notation "positiveWeight" => subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

theorem measurable_subperiodSplitPositiveBranchWeight (hRoot : root ∉ F) (q : ℝ) (s : RemainingArm F → Bool)
    (x y : X) : Measurable (positiveWeight hRoot q s x y) := by
  have hBase := measurable_subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot x y
  have hSel := measurable_subperiodSplitCutoffSelectionWeight b root v hr τ σ Finset.univ F radius regularity
    clearance anchorCap visitorCap baseline fill q s
  have hRead : Measurable (fun z : Z ↦ (z, observed x y z)) :=
    measurable_id.prodMk (measurable_subperiodSplitObservedEndpoints b root F x y)
  exact hBase.mul (hSel.comp hRead).ennreal_ofReal

/-- The actual split branch with its positive comparison selection exposed. -/
def subperiodSplitPositiveBranchMeasure (hRoot : root ∉ F) (q : ℝ) (x y : X) :
    Measure ((RemainingArm F → Bool) × Z) :=
  ∑ s : RemainingArm F → Bool,
    ((reference 0 0).withDensity (positiveWeight hRoot q s x y)).map (fun z ↦ (s, z))

local notation "positiveLaw" => subperiodSplitPositiveBranchMeasure b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- On records of nonzero physical base, the finite selection expansion
is positive and its sum recovers the actual split density. -/
theorem subperiodSplitPositiveBranchWeight_sum (hRoot : root ∉ F) (x y : X) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (z : Z) (hMean : base hRoot x y z ≠ 0 → ∀ e ∈ cutoff z,
      (∫ a, (cutModel z).deficit e (fun j ↦ a j.val) ∂(cutModel z).sample (observed x y z)) ≤ ε) :
    (∑ s : RemainingArm F → Bool, positiveWeight hRoot q s x y z) =
      base hRoot x y z * ENNReal.ofReal ((cutModel z).interactionWeight (observed x y z)) := by
  by_cases h0 : base hRoot x y z = 0
  · simp only [subperiodSplitPositiveBranchWeight, h0, zero_mul, Finset.sum_const_zero]
  · let m := cutModel z
    let u := observed x y z
    have hDegree (j : RemainingArm F) : (m.edges.filter fun e ↦ j ∈ m.ends e).card ≤ anchorCap :=
      CanonicalSubperiodPair.cutoffEdges_degree_le (freezeData 0 0) τ σ F z.1 hRad j
    have : IsProbabilityMeasure (m.sample u) := m.markov.isProbabilityMeasure u
    let read (j : RemainingArm F) (a : Live) := a j
    have h₀ (e : CanonicalSubperiodPair.Edge τ σ F) (a : Live) : 0 ≤ armDeficit m.ends m.deficit read e a :=
      m.deficit_nonneg e _
    have h₁ (e : CanonicalSubperiodPair.Edge τ σ F) (a : Live) : armDeficit m.ends m.deficit read e a ≤ 1 :=
      m.deficit_le_one e _
    have hMean' : ∀ e ∈ m.edges, (∫ a, armDeficit m.ends m.deficit read e a ∂m.sample u) ≤ ε := hMean h0
    have hPoint := openArmInteractionExpansion_positive_and_joint_inclusion (μ := m.sample u) m.ends m.edges
      (fun e _ ↦ CanonicalSubperiodPair.ends_card τ σ F e) anchorCap hDegree m.deficit m.measurable_deficit
      read (fun j ↦ measurable_pi_apply j) (m.independent u) h₀ h₁ hε hq hq₁ hScale hqSmall hMean'
    have hNonneg (s : RemainingArm F → Bool) : 0 ≤ m.selectionWeight q s u := by
      unfold OpenArmEndpointModel.selectionWeight cuttingLabelProbability
      refine (mul_pos (Finset.prod_pos fun j _ ↦ ?_) (hPoint.2.1 s)).le
      split_ifs
      · exact hq
      · linarith
    change (∑ s : RemainingArm F → Bool, base hRoot x y z * ENNReal.ofReal (m.selectionWeight q s u)) =
      base hRoot x y z * ENNReal.ofReal (m.interactionWeight u)
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hNonneg s)]
    exact congrArg (fun t : ℝ ↦ base hRoot x y z * ENNReal.ofReal t) hPoint.1

/-- Forgetting the positive selection returns the projected physical split
slice, under the one-edge deficit bound only where the base is nonzero. -/
theorem map_forget_subperiodSplitPositiveBranchMeasure (hl : 0 < l) (hRoot : root ∉ F) (x y : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ z, base hRoot x y z ≠ 0 → ∀ e ∈ cutoff z,
      (∫ a, (cutModel z).deficit e (fun j ↦ a j.val) ∂(cutModel z).sample (observed x y z)) ≤ ε) :
    let D := freezeData x y
    let G := D.dynamicGeometry baseline
    (positiveLaw hRoot q x y).map Prod.snd =
      (subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill).map Prod.fst := by
  intro D G
  rw [map_subperiodSplitSliceLaw_fst_cutoffModel b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hl hRoot x y hRange]
  unfold subperiodSplitPositiveBranchMeasure
  rw [Measure.map_finset_sum' measurable_snd.aemeasurable]
  have hMap (s : RemainingArm F → Bool) :
      (((reference 0 0).withDensity (positiveWeight hRoot q s x y)).map (fun z ↦ (s, z))).map Prod.snd =
        (reference 0 0).withDensity (positiveWeight hRoot q s x y) := by
    have hs : Measurable (fun z : Z ↦ (s, z)) := measurable_const.prodMk measurable_id
    rw [Measure.map_map measurable_snd hs]
    exact Measure.map_id
  simp only [hMap]
  rw [← Measure.sum_fintype, ← withDensity_tsum (fun s ↦ measurable_subperiodSplitPositiveBranchWeight
    b root v l hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot q s x y)]
  apply congrArg (reference 0 0).withDensity
  funext z
  simp only [tsum_fintype, Finset.sum_apply]
  exact subperiodSplitPositiveBranchWeight_sum b root v l hr τ σ F radius regularity clearance anchorCap visitorCap
    baseline fill hRoot x y hRad hε hq hq₁ hScale hqSmall z (hMean z)

end
end BoseEinstein
