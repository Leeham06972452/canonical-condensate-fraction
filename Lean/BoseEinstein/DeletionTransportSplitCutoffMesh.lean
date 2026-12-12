import BoseEinstein.DeletionTransportClosedCutoffMesh
import BoseEinstein.OpenArmSplitSubperiodEndpointModel

/-! # Brownian mesh bound for the normalized split cutoff sample -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Arm" => SubperiodSplitArm b
local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "geom" => fun x y ↦ subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "tested" => fun x y ↦ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity
  clearance anchorCap visitorCap baseline Finset.univ fill
local notation "accepted" => subperiodSplitAcceptedArmKernel b root v hr τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "model" => subperiodSplitEndpointModel b root v hr τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "readPath" => openArmPinnedSamplePath b.side r ∘ (Prod.snd : Arm → OpenArmPinnedSample)

set_option maxHeartbeats 950000 in
/-- A split arm normalized after the actual recorded test is dominated by
twice the free bridge on any fibre retaining at least half the free mass. -/
theorem subperiodSplitAcceptedArm_projected_domination (x y : X) (z : Z) (j : RemainingArm F)
    (hFraction : (2 : ℝ≥0∞)⁻¹ ≤ (tested x y) z j univ) :
    let D := (geom) x y
    let pin := subperiodSplitArmPins b root τ σ x y j.val z.1
    let T := (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j
    (accepted j ((x, y), z)).map readPath ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, b.side⟩ r pin ∧
      ∀ᵐ a ∂accepted j ((x, y), z), FitsAnchor D τ σ F z.1 j a ∧ a ∈ T := by
  intro D pin T
  let K := subperiodSplitLiftedKernel b hr root τ σ x y j.val z.1
  let ν := (tested x y) z j
  let m := ν univ
  have hPos : m ≠ 0 := ((show 0 < (2 : ℝ≥0∞)⁻¹ by norm_num).trans_le hFraction).ne'
  have hLaw : accepted j ((x, y), z) = m⁻¹ • ν := by
    rw [subperiodSplitAcceptedArmKernel_apply, ite_eq_right hPos]
  have hRef : K = openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side hr pin := rfl
  have hRead : Measurable readPath := (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd
  have hMap : K.map readPath = freePinnedPathLaw ⟨1, b.side⟩ r pin := by
    rw [hRef, ← Kernel.map_apply _ hRead, openArmTaggedLiftedPinnedKernel_map_path]
    rfl
  constructor
  · have hLe : ν ≤ K := subperiodSplitTestedArmMeasure_le b root v τ σ F hr x y radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z j
    have hBound : m⁻¹ ≤ 2 := by simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hFraction
    rw [hLaw, Measure.map_smul _ hRead.aemeasurable, ← hMap]
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' hBound (Measure.map_mono hLe hRead s)
  · have hT : MeasurableSet T := measurable_prodMk_left (x := z)
      ((D.dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed
        Finset.univ F D.markPosition D.measurable_markPositions fill j)
    have hFit : ∀ᵐ a ∂K, FitsAnchor D τ σ F z.1 j a :=
      fitsAnchor_splitSubperiod_ae b τ σ F hr radius regularity clearance anchorCap visitorCap root x y z.1 j
    have hFitR : ∀ᵐ a ∂K.restrict T, FitsAnchor D τ σ F z.1 j a :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hFit
    have hAC : ν ≪ K.restrict T := withDensity_absolutelyContinuous _ _
    rw [hLaw]
    exact Measure.ae_smul_measure (hAC.ae_le (hFitR.and (ae_restrict_mem hT))) _

set_option maxHeartbeats 1200000 in
/-- The split cutoff sample has the same Brownian bound for each retained
edge at its observed endpoints. This uses the real accepted split arms. -/
theorem integral_subperiodSplitCutoffEndpointModel_deficit_le {J : Type*} [Fintype J]
    (x y : X) (z : Z) (hRoot : root ∉ F) (k : Edge τ σ F)
    (hk : k ∈ cutoffEdges ((geom) x y) τ σ F z.1)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2)
    (good : RemainingArm F → Set (ConfigurationPath 1 b.side))
    (hGood : ∀ j, MeasurableSet (good j))
    (hFraction : ∀ i : ends τ σ F k, (2 : ℝ≥0∞)⁻¹ ≤ (tested x y) z i univ)
    (q : J → Time × Time) {δ var : ℝ} (hδ : 0 ≤ δ) (hVarPos : 0 < var)
    (hVar : ∀ j, var ≤ (legVariance r (q j).1 : ℝ) ∨ var ≤ (legVariance r (q j).2 : ℝ))
    (hCover : (good (left τ σ F k) ×ˢ good (right τ σ F k)) ∩
      openArmCanonicalContact b.side (canonicalSubperiodMutualTimes r).overlap (confinementRange v) ⊆
      ⋃ m, deletionArmPairBall b.side (q m) δ) :
    let D := (geom) x y
    let M := model (cutoffEdges D τ σ F z.1) z
    (∀ (i : ends τ σ F k) (a : Arm), FitsAnchor D τ σ F z.1 i a →
      a ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z i →
      readPath a ∈ good i) →
    (∫ a, deficit τ σ F v r k (fun i ↦ a i.val) ∂M.sample (subperiodSplitObservedEndpoints b root F x y z)) ≤
      (Fintype.card J : ℝ) * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * var))⁻¹) ^ 3) := by
  intro D M hPhysical
  let u := subperiodSplitObservedEndpoints b root F x y z
  let ν (i : RemainingArm F) := accepted i ((x, y), z)
  let pin (i : RemainingArm F) := subperiodSplitArmPins b root τ σ x y i.val z.1
  let anchor (i : RemainingArm F) := observedAnchor D τ σ F z.1 i
  have (i : RemainingArm F) : IsProbabilityMeasure (ν i) :=
    inferInstanceAs (IsProbabilityMeasure (accepted i ((x, y), z)))
  have hDist : torusDistance b.side (anchor (left τ σ F k)) (anchor (right τ σ F k)) ≤ 21 * radius :=
    ((mem_cutoffEdges D τ σ F z.1 k).mp hk).1
  have hSample : M.sample u = Measure.pi ν := by
    rw [subperiodSplitEndpointModel_sample b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill _ z u hRoot, subperiodSplitEndpointObservation_observed]
  have hDom (i : ends τ σ F k) := subperiodSplitAcceptedArm_projected_domination
    b root v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill x y z i (hFraction i)
  rw [hSample]
  refine integral_canonicalSubperiodPair_deficit_le_of_projected b v hr τ σ F radius k ν pin anchor hDist
    hSide good hGood (fun i ↦ (hDom i).1) ?_ q hδ hVarPos hVar hCover
  intro i
  filter_upwards [(hDom i).2] with a ha
  exact ⟨hPhysical i a ha.1 ha.2, CanonicalSubperiodPair.projected_mem_confined_of_allowed
    b τ σ F baseline fill D z.1 z.2 i a ha.1 ha.2⟩

end
end BoseEinstein
