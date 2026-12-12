import BoseEinstein.OpenArmCanonicalSubperiodEndpointRegularity
import BoseEinstein.OpenArmCanonicalSubperiodCutoffEndpoint

/-! # Positive selection and retained Gibbs kernels for the physical closed cutoff -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere
open scoped ENNReal MeasureTheory

noncomputable section

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Arm" => CanonicalSubperiodLift b
local notation "E" => CanonicalSubperiodPair.Edge τ σ F
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "fullModel" => canonicalSubperiodEndpointModel b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "cutModel" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "base[" l "]" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill

private theorem augmentedExteriorMeasure_slice {Y I X V J : Type*}
    [MeasurableSpace Y] [MeasurableSpace X] [Fintype V] [DecidableEq V]
    {A : V → Type*} [∀ j, MeasurableSpace (A j)]
    (m : Y → OpenArmEndpointModel I X V J A) (ν : Measure (Y × (I → X))) (q : ℝ)
    (g : Y × (I → X) → ℝ≥0∞) (s : V → Bool) :
    ((OpenArmEndpointModel.augmentedExteriorMeasure m ν q g).restrict {p | p.2.1 = s}).map
      (fun p ↦ (p.1, p.2.2)) =
      ν.withDensity (fun p ↦ g p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2)) := by
  classical
  let W := Y × ((V → Bool) × (I → X))
  let forget (p : W) := (p.1, p.2.2)
  let ins (t : V → Bool) (p : Y × (I → X)) : W := (p.1, t, p.2)
  let C : Set W := {p | p.2.1 = s}
  have hF : Measurable forget := measurable_fst.prodMk measurable_snd.snd
  have hI (t : V → Bool) : Measurable (ins t) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hC : MeasurableSet C := measurable_snd.fst (measurableSet_singleton s)
  change ((OpenArmEndpointModel.augmentedExteriorMeasure m ν q g).restrict C).map forget = _
  ext B hB
  rw [Measure.map_apply hF hB, Measure.restrict_apply (hF hB)]
  unfold OpenArmEndpointModel.augmentedExteriorMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single s]
  · rw [Measure.map_apply (hI s) ((hF hB).inter hC)]
    congr 1
    ext p
    simp [ins, forget, C]
  · intro t _ ht
    rw [Measure.map_apply (hI t) ((hF hB).inter hC)]
    have hEmpty : ins t ⁻¹' (forget ⁻¹' B ∩ C) = ∅ := by
      ext p
      simp [ins, forget, C, ht]
    rw [hEmpty, measure_empty]
  · simp

private theorem measurable_canonicalSubperiodFixedGraphSelection (J : Finset E)
    (q : ℝ) (s : RemainingArm F → Bool) :
    Measurable (fun p : Obs × U ↦ ({ fullModel p.1 with edges := J } :
      OpenArmEndpointModel _ _ _ _ (fun _ ↦ Arm)).selectionWeight q s p.2) := by
  let κ := canonicalSubperiodJointSample b v hr τ σ Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill
  let d := CanonicalSubperiodPair.deficit τ σ F v r
  change Measurable (fun p : Obs × U ↦ cuttingLabelProbability (fun _ : RemainingArm F ↦ q) s *
    armInteractionExpansion J (openArmSupport (CanonicalSubperiodPair.ends τ σ F)) q
      (fun H ↦ ∫ a, ∏ e ∈ H, d e (fun j ↦ a j.val) ∂κ p) s)
  unfold armInteractionExpansion
  refine measurable_const.mul (Finset.measurable_sum _ fun H _ ↦ ?_)
  split_ifs
  · apply measurable_const.mul
    have hProd : Measurable (fun a : RemainingArm F → Arm ↦ ∏ e ∈ H, d e (fun j ↦ a j.val)) :=
      Finset.measurable_prod _ fun e _ ↦ (CanonicalSubperiodPair.measurable_deficit τ σ F v r e).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
    exact ((hProd.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  · exact measurable_const

set_option maxHeartbeats 1500000 in
theorem measurable_canonicalSubperiodCutoffSelectionWeight (q : ℝ) (s : RemainingArm F → Bool) :
    Measurable (fun p : Obs × U ↦ (cutModel p.1).selectionWeight q s p.2) := by
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let Q := Obs × U
  let cut (p : Q) := canonicalSubperiodClosedCutoffEdges b (r := r) τ σ F radius regularity
    clearance anchorCap visitorCap p.1
  let f (J : Finset E) (p : Q) := ({ fullModel p.1 with edges := J } :
    OpenArmEndpointModel _ _ _ _ (fun _ ↦ Arm)).selectionWeight q s p.2
  let obs (p : Q) := (canonicalSubperiodArmRecord b F (p.1, 0)).1
  have hObs : Measurable obs := (measurable_canonicalSubperiodArmRecord b F).fst.comp
    (measurable_fst.prodMk measurable_const)
  have hEdge (e : E) : MeasurableSet {p : Q | e ∈ cut p} :=
    hObs (measurableSet_mem_cutoffEdges D τ σ F e)
  have hFibre (J : Finset E) : MeasurableSet {p : Q | cut p = J} := by
    have hEq : {p : Q | cut p = J} = ⋂ e : E, {p : Q | e ∈ cut p ↔ e ∈ J} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      exact Finset.ext_iff
    rw [hEq]
    apply MeasurableSet.iInter
    intro e
    by_cases he : e ∈ J
    · simpa only [he, iff_true] using hEdge e
    · simp only [he, iff_false]
      exact (hEdge e).compl
  have hSum : (fun p : Q ↦ f (cut p) p) = fun p ↦ ∑ J : Finset E,
      ({p : Q | cut p = J}).indicator (f J) p := by
    funext p
    rw [Finset.sum_eq_single (cut p)]
    · exact (indicator_of_mem (show p ∈ {x : Q | cut x = cut p} from rfl) _).symm
    · exact fun J _ h ↦ indicator_of_notMem (fun hJ ↦ h hJ.symm) _
    · simp
  change Measurable (fun p : Q ↦ f (cut p) p)
  rw [hSum]
  exact Finset.measurable_sum _ fun J _ ↦ (measurable_canonicalSubperiodFixedGraphSelection b v hr τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill J q s).indicator (hFibre J)

set_option maxHeartbeats 1500000 in
private theorem canonicalSubperiod_cutoff_base_mul_interaction_eq (l : ℝ) (hRange : confinementRange v ≤ radius)
    (e : Obs) (u : U) :
    base[l] (e, u) * ENNReal.ofReal ((fullModel e).interactionWeight u) =
      base[l] (e, u) * ENNReal.ofReal ((cutModel e).interactionWeight u) := by
  let c := canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill
  let H := canonicalSubperiodMarkSeparation b Finset.univ F clearance
  let f (p : Obs × U) := ∏ j : RemainingArm F, canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill j
      (p.1, p.2 (canonicalSubperiodRemainingPair b F j))
  change c e * H.indicator f (e, u) * _ = c e * H.indicator f (e, u) * _
  by_cases h : (e, u) ∈ H
  · rw [indicator_of_mem h, mul_assoc, mul_assoc]
    exact congrArg (c e * ·) (canonicalSubperiodCutoffEndpointModel_weighted_moment_eq b v hr τ σ F
      radius regularity clearance anchorCap visitorCap baseline fill hRange e u)
  · rw [indicator_of_notMem h, mul_zero, zero_mul, zero_mul]

set_option maxHeartbeats 1500000 in
/-- On the closed terminal slice, the physical bounded-degree cutoff
supports a positive selection law with the uniform mean hypothesis only
on admissible positive-base endpoints. -/
theorem map_forget_canonicalSubperiodCutoffPositiveRecord
    {l : ℝ} (hl : 0 < l) (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3) :
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let assign := subperiodCanonicalAssignment τ σ
    let κ := canonicalSubperiodLiftKernel b hr τ σ
    let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : Arm) :=
      openArmPinnedSamplePath b.side r a.2
    let W (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → Arm)) :=
      subperiodOuterHeat b l r τ σ p.1 * subperiodFreezeWeight assign read (subperiodOuterExterior b) v l r p
    let ν := subperiodOuterRecordLaw b l
    let split := splitCanonicalSubperiodFrozenMarks b F
    (∀ z u, base[l] (z, u) ≠ 0 → ∀ e ∈ (cutModel z).edges,
      (∫ a, (cutModel z).deficit e (fun j ↦ a j.val) ∂(cutModel z).sample u) ≤ ε) →
    (OpenArmEndpointModel.augmentedExteriorMeasure cutModel ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume)
      q base[l]).map (fun p ↦ (p.1, p.2.2)) =
    (((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict {p | G.terminalSet Finset.univ D.markPosition p = F}).map
      (split ∘ Prod.fst ∘ exposeFrozenArmArray F) := by
  intro D G assign κ read W ν split hMean
  rw [map_restrict_canonicalSubperiodDynamicFreeze_accepted_mark_model b v hr τ σ Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill hl (Finset.subset_univ F)]
  rw [OpenArmEndpointModel.augmentedExteriorMeasure_map_forget cutModel _ base[l]
    (measurable_canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill) anchorCap (fun _ e _ ↦ CanonicalSubperiodPair.ends_card τ σ F e)
    (canonicalSubperiodCutoffEndpointModel_degree_le b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRadius) hε hq hq₁ hScale hqSmall
    (measurable_canonicalSubperiodCutoffSelectionWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q) hMean]
  congr 1
  funext p
  exact (canonicalSubperiod_cutoff_base_mul_interaction_eq b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill l hRange p.1 p.2).symm

set_option maxHeartbeats 1600000 in
/-- In the actual cutoff selection summand, retained free marks have the
normalized Gibbs kernel given the random record and other marks. -/
theorem canonicalSubperiodCutoffSummand_retainedGibbs {l : ℝ} (hl : 0 < l)
    (hSide : r ≤ b.side.val ^ 2) (q : ℝ) (s : RemainingArm F → Bool)
    (R : Finset {i : Fin b.particles // i ∉ F}) :
    let I := {i : Fin b.particles // i ∉ F}
    let ν := canonicalSubperiodFrozenMarkPrior b l hr τ σ F
    let μ := (volume : Measure (Torus b.side))
    let f := canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let bad (x y : Torus b.side) := torusDistance b.side x y ≤ clearance
    let T := splitOpenArmRecordedPositions (Z := Obs) (X := Torus b.side) R
    let P := ((OpenArmEndpointModel.augmentedExteriorMeasure cutModel
      (ν.prod (Measure.pi fun _ : I ↦ μ)) q base[l]).restrict {p | p.2.1 = s}).map
      (fun p ↦ (p.1, p.2.2))
    let G := fun p : (Obs × ({i // i ∉ R} → Torus b.side)) × (R → Torus b.side) ↦
      deletionRetainedPositionWeight R bad (f p.1.1) (p.1.2, p.2)
    R ⊆ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
      canonicalSubperiodRemainingPair b F j = i → s j = false) →
    P.map T = (P.map (Prod.fst ∘ T)) ⊗ₘ deletionExteriorConditional (Measure.pi fun _ : R ↦ μ) G := by
  intro I ν μ f bad T P G hR
  have hFree (z : Obs) : R ⊆ (cutModel z).freePairs s := hR
  have hPrior := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure ν := by dsimp [ν, canonicalSubperiodFrozenMarkPrior]; infer_instance
  have : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have hMeas : ∀ i, Measurable (fun p : Obs × Torus b.side ↦ f p.1 i p.2) :=
    measurable_canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
  have hNonneg (z : Obs) (i : I) (x : Torus b.side) : 0 ≤ f z i x :=
    indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  have hBad : MeasurableSet {p : Torus b.side × Torus b.side | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  let c := canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill
  let J := Finset.univ.filter fun p : I × I ↦ p.1 ≠ p.2
  have hWeight : base[l] = fun p ↦ c p.1 * ENNReal.ofReal (deletionPositionGibbsWeight J (f p.1)
      (fun x y ↦ if bad x y then 0 else 1) p.2) :=
    funext fun p ↦ canonicalSubperiodPhysicalEndpointBase_eq_retainedGibbs b v l hr τ σ F radius
      regularity clearance anchorCap visitorCap baseline fill p.1 p.2
  have hSel : Measurable (fun p : Obs × U ↦ (cutModel p.1).selectionWeight q s p.2) :=
    measurable_canonicalSubperiodCutoffSelectionWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s
  have hRecord : Measurable c := measurable_canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill
  have hInt : ∀ z i, Integrable (f z i) μ :=
    integrable_canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hSide
  unfold P
  rw [augmentedExteriorMeasure_slice]
  rw [hWeight]
  exact OpenArmEndpointModel.recordedExteriorSummand_map_split_retained cutModel ν μ q s R hFree hSel c
    hRecord f hMeas hNonneg hInt bad hBad

end
end BoseEinstein
