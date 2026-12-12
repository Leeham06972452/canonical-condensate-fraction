import BoseEinstein.CanonicalSubperiodTerminalLabelTilt

/-! # Measurability of the physical terminal one-body probability -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private subperiodSplitRootArmEquiv from BoseEinstein.OpenArmSplitSubperiodArmProduct
open private splitVariableReference splitVariableArmWeight measurable_splitVariableArmWeight
  splitWeightedArmMass_eq_tested from BoseEinstein.OpenArmSplitSubperiodEndpointModel
open private weightedArmMass from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

noncomputable section

variable {b : Box} (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t)

local notation "Pos" => Torus b.side
local notation "Y" => SubperiodRemainderFibre b t
local notation "Bath" => {i : Fin b.particles // i ≠ Sigma.fst t}
local notation "F" => SubperiodRemainderTag.frozen t
local notation "zOf" => subperiodTerminalSplitRecord t

private theorem measurable_subperiodTerminalBathCenter (i : Bath) :
    Measurable (fun p : Y ↦ subperiodTerminalBathCenter t p i) :=
  (measurable_pi_apply i).comp
    ((splitSubperiodSplitFrozenMarks b t.1 F t.root_not_mem_frozen).symm.measurable.fst.fst.snd)

set_option maxHeartbeats 700000 in
theorem measurableSet_mem_subperiodTerminalOtherRetained (width : ℝ) (i : Bath) :
    MeasurableSet {p : Y | i ∈ subperiodTerminalOtherRetained t p a width} := by
  let pin (d : Fin 2) (p : Y) := (subperiodHalfAt (zOf p).1.2 d).1
    ((subperiodCanonicalAssignment a.1.val a.2.val d).symm i.val)
  have hPin (d : Fin 2) : Measurable (pin d) := by
    let e := splitSubperiodSplitFrozenMarks b t.1 F t.root_not_mem_frozen
    exact (measurable_pi_apply _).comp ((measurable_subperiodHalfAt d).fst.comp e.symm.measurable.fst.snd)
  let dist := Function.uncurry (torusDistance b.side) ∘ (fun p : Y ↦ (pin 0 p, pin 1 p))
  have hD : Measurable dist := (continuous_torusDistance b.side).measurable.comp ((hPin 0).prodMk (hPin 1))
  have hC : MeasurableSet {p : Y | dist p ≤ width} :=
    measurableSet_le hD measurable_const
  have hEq : {p : Y | i ∈ subperiodTerminalOtherRetained t p a width} =
      {p : Y | i.val ∉ t.recorded} ∩ {p : Y | dist p ≤ width} := by
    ext p
    simp only [subperiodTerminalOtherRetained, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ofPred_eq, mem_inter_iff]
    rfl
  rw [hEq]
  exact (MeasurableSet.const (i.val ∉ t.recorded)).inter hC

variable (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "K" => fun p ↦ subperiodTerminalPairKernel v hr radius regularity clearance anchorCap
  visitorCap baseline fill t p a

set_option maxHeartbeats 1300000 in
theorem measurable_subperiodTerminalPairKernel_joint (d : Fin 2) :
    Measurable (fun p : Y × Pos ↦ K p.1 d p.2) := by
  let j := subperiodSplitRootArm t.root_not_mem_frozen d
  let e := splitSubperiodSplitFrozenMarks b t.1 F t.root_not_mem_frozen
  let ref := splitVariableReference b t.1 hr a.1.val a.2.val F j
  let w := splitVariableArmWeight b t.1 v (r := r) a.1.val a.2.val Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill j
  have hw : Measurable w := measurable_splitVariableArmWeight b t.1 v (r := r) a.1.val a.2.val Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill j
  let read (p : Y × Pos) := ((p.2, p.2), e.symm p.1)
  have hRead : Measurable read :=
    (measurable_snd.prodMk measurable_snd).prodMk (e.symm.measurable.comp measurable_fst)
  let test := weightedArmMass ref w ∘ read
  have hTest : Measurable test := (hw.lintegral_kernel_prod_right' (κ := ref)).comp hRead
  let pins (p : Y × Pos) := (subperiodTerminalPairAnchor t p.1 a d, p.2)
  have hPins : Measurable pins :=
    ((measurable_subperiodTerminalPairAnchor t a d).comp measurable_fst).prodMk measurable_snd
  let H := Function.uncurry (freeTorusHeatKernel b.side r) ∘ pins
  have hHeat : Measurable H := (measurable_freeTorusHeatKernel b.side r).comp hPins
  have eq (p : Y × Pos) : K p.1 d p.2 = H p * test p := by
    let x := p.2
    let z := e.symm p.1
    have hTestEq : test p = subperiodSplitTestedArmMeasure b t.1 v a.1.val a.2.val F
        hr x x radius regularity clearance anchorCap visitorCap baseline Finset.univ fill z j univ :=
      splitWeightedArmMass_eq_tested b t.1 v hr a.1.val a.2.val Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j x x z
    rw [hTestEq]
    have hHalf : subperiodHalfAt (p.2, p.2) d = p.2 := by fin_cases d <;> rfl
    simp only [subperiodTerminalPairKernel, subperiodSplitObservedArmFactor, subperiodSplitRootArm,
      subperiodSplitMarkPosition_root, hHalf, subperiodSplitArmFreeHeat]
    rfl
  rw [funext eq]
  exact hHeat.mul hTest

local notation "raw" => fun p ↦ subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a
local notation "unary" => fun p ↦ subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a

set_option maxHeartbeats 1100000 in
theorem measurable_subperiodTerminalRetainedUnaryRaw_joint (width : ℝ) :
    Measurable (fun p : Y × Pos ↦ raw p.1 width p.2) := by
  let B (p : Y) := Finset.univ \ subperiodTerminalOtherRetained t p a width
  let w (p : Y × Pos) := ∏ d : Fin 2, (K p.1 d p.2).toReal
  have hw : Measurable w := Finset.measurable_prod _ fun d _ ↦
    (measurable_subperiodTerminalPairKernel_joint t a v hr radius regularity clearance
      anchorCap visitorCap baseline fill d).ennreal_toReal
  let E : Set (Y × Pos) := {p | p.2 ∈ deletionRetainedFixedAllowed b.side (B p.1)
    (subperiodTerminalBathCenter t p.1) clearance}
  let R (j : Bath) : Set (Y × Pos) := {p | j ∈ subperiodTerminalOtherRetained t p.1 a width}
  let C (j : Bath) : Set (Y × Pos) := {p |
    clearance < torusDistance b.side (subperiodTerminalBathCenter t p.1 j) p.2}
  have hE : E = ⋂ j, R j ∪ C j := by
    ext p
    simp only [E, C, B, R, deletionRetainedFixedAllowed, deletionTorusExclusionBall,
      mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, not_exists, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_le]
    apply forall_congr'
    intro j
    tauto
  have hC (j : Bath) : MeasurableSet (C j) := by
    let pins (p : Y × Pos) := (subperiodTerminalBathCenter t p.1 j, p.2)
    have hp : Measurable pins :=
      ((measurable_subperiodTerminalBathCenter t j).comp measurable_fst).prodMk measurable_snd
    have hd : Measurable (Function.uncurry (torusDistance b.side) ∘ pins) :=
      (continuous_torusDistance b.side).measurable.comp hp
    exact measurableSet_lt measurable_const hd
  have he : MeasurableSet E := by
    rw [hE]
    exact MeasurableSet.iInter fun j ↦
      (measurable_fst (measurableSet_mem_subperiodTerminalOtherRetained t a width j)).union (hC j)
  exact hw.indicator he

theorem measurable_subperiodTerminalUnaryCellProbability (width : ℝ) (Q : Set Pos) :
    Measurable (fun p : Y ↦ ∫ x in Q, unary p width x) := by
  let f (p : Y × Pos) := raw p.1 width p.2
  have hf : Measurable f := measurable_subperiodTerminalRetainedUnaryRaw_joint t a v hr radius regularity
    clearance anchorCap visitorCap baseline fill width
  have hI (μ : Measure Pos) [SFinite μ] : Measurable (fun p : Y ↦ ∫ x, f (p, x) ∂μ) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hEq : (fun p : Y ↦ ∫ x in Q, unary p width x) =
      fun p ↦ ((∫ x in Q, f (p, x)) / ∫ x, f (p, x)) := by
    funext p
    exact integral_div _ _
  rw [hEq]
  exact (hI (volume.restrict Q)).div (hI volume)

theorem subperiodTerminalUnaryCellProbability_mem_Icc (width : ℝ) (Q : Set Pos) (p : Y)
    (hInt : Integrable (raw p width) volume) :
    (∫ x in Q, unary p width x) ∈ Icc (0 : ℝ) 1 := by
  let f := raw p width
  let Z := ∫ x, f x
  have h₀ (x : Pos) : 0 ≤ f x := by
    unfold f subperiodTerminalRetainedUnaryRaw deletionTerminalPairedSummand
    exact indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x
  change (∫ x in Q, f x / Z) ∈ Icc (0 : ℝ) 1
  rw [integral_div]
  have hN : 0 ≤ Z := integral_nonneg h₀
  refine ⟨div_nonneg (integral_nonneg h₀) hN, ?_⟩
  by_cases hz : Z = 0
  · simp [hz]
  · exact (div_le_one (lt_of_le_of_ne hN (Ne.symm hz))).mpr
      (setIntegral_le_integral hInt (Filter.Eventually.of_forall h₀))

end
end BoseEinstein
