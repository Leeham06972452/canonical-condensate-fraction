import BoseEinstein.DeletionTransportPinnedPairMesh
import BoseEinstein.OpenArmCanonicalSubperiodCutoffEndpoint

/-! # Brownian mesh bound for the normalized closed cutoff sample -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

private theorem acceptedArm_eq_smul_of_fraction {A : Type*} [MeasurableSpace A]
    {ν K : Measure A} {w : A → ℝ≥0∞} {W H : ℝ≥0∞}
    (hPos : 0 < H) (hTop : W ≠ ∞) (hFrac : H * (2 : ℝ≥0∞)⁻¹ ≤ W)
    (hScale : W • ν = H • K.withDensity w) :
    ν = (W⁻¹ * H) • K.withDensity w ∧ W⁻¹ * H ≤ 2 := by
  have hW : W ≠ 0 := ((ENNReal.mul_pos hPos.ne' (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)).trans_le hFrac).ne'
  constructor
  · have h := congrArg (W⁻¹ • ·) hScale
    simpa only [smul_smul, ENNReal.inv_mul_cancel hW hTop, one_smul] using h
  · have h := mul_le_mul_of_nonneg_left hFrac (show 0 ≤ W⁻¹ from bot_le)
    rw [ENNReal.inv_mul_cancel hW hTop, ← mul_assoc] at h
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (2 : ℝ≥0∞) from bot_le)
    simpa only [mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞), mul_one, one_mul] using h'

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Arm" => CanonicalSubperiodLift b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "weight" => canonicalSubperiodRecordedArmWeight b v (r := r) τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "density" => canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "accepted" => canonicalSubperiodAcceptedArmKernel b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "readPath" => openArmPinnedSamplePath b.side r ∘ (Prod.snd : Arm → OpenArmPinnedSample)
local notation "cutModel" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1000000 in
/-- The normalized closed accepted kernel projects to a law dominated by
twice the free bridge and is supported on the actual survivor tests. -/
theorem canonicalSubperiodAcceptedArm_projected_domination (j : RemainingArm F)
    (p : SubperiodFrozenMarkExterior b F × Torus b.side)
    (hFraction : canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2 * (2 : ℝ≥0∞)⁻¹ ≤ density j p) :
    let z := canonicalSubperiodArmRecord b F p
    let pin := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j.val z.1
    let T := ((D).dynamicGeometry baseline).allowedArms Finset.univ F (D).markPosition fill z j
    (accepted j p).map readPath ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, b.side⟩ r pin ∧
      ∀ᵐ a ∂accepted j p, FitsAnchor D τ σ F z.1 j a ∧ a ∈ T := by
  intro z pin T
  let K := canonicalSubperiodRecordedArmKernel b hr τ σ F j p
  let W := density j p
  let H := canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2
  let w (a : Arm) := weight j (p, a)
  have hHeat : 0 < H := by
    have h := (freeEndpointKernel_pos_ne_top ⟨1, b.side⟩ hr
      (fun _ ↦ (subperiodHalfAt p.1.1.1.2 j.val.2).1
        ((subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1), fun _ ↦ p.2)).1
    simpa only [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one, H, canonicalSubperiodArmHeat] using h
  have hWTop : W ≠ ∞ :=
    canonicalSubperiodRecordedArmDensity_ne_top b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j p
  have hScale : W • accepted j p = H • K.withDensity w :=
    canonicalSubperiodRecordedArmDensity_smul b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j p
  obtain ⟨hLaw, hBound⟩ := acceptedArm_eq_smul_of_fraction hHeat hWTop hFraction hScale
  have hRead : Measurable readPath := (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd
  have hRef : K = openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side hr pin := rfl
  have hMap : K.map readPath = freePinnedPathLaw ⟨1, b.side⟩ r pin := by
    rw [hRef, ← Kernel.map_apply _ hRead, openArmTaggedLiftedPinnedKernel_map_path]
    rfl
  have hwLe (a : Arm) : w a ≤ 1 :=
    canonicalSubperiodRecordedArmWeight_le_one b v (r := r) τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j (p, a)
  have hLe : K.withDensity w ≤ K :=
    (withDensity_mono (Eventually.of_forall hwLe)).trans_eq withDensity_one
  constructor
  · rw [hLaw, Measure.map_smul _ hRead.aemeasurable, ← hMap]
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' hBound (Measure.map_mono hLe hRead s)
  · have hT : MeasurableSet T := measurable_prodMk_left (x := z)
      (((D).dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed
        Finset.univ F (D).markPosition (D).measurable_markPositions fill j)
    have hwT : w = T.indicator (fun a ↦
        canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ a) *
        canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ a)) := by
      funext a
      let U : Set ((SubperiodFrozenMarkExterior b F × Torus b.side) × Arm) :=
        {q | q.2 ∈ ((D).dynamicGeometry baseline).allowedArms Finset.univ F (D).markPosition
          fill (canonicalSubperiodArmRecord b F q.1) j}
      change U.indicator _ (p, a) = _
      by_cases ha : a ∈ T
      · rw [indicator_of_mem ha, indicator_of_mem (show (p, a) ∈ U from ha)]
        rfl
      · rw [indicator_of_notMem ha, indicator_of_notMem (show (p, a) ∉ U from ha)]
    have hFit : ∀ᵐ a ∂K, FitsAnchor D τ σ F z.1 j a :=
      fitsAnchor_canonicalSubperiod_ae b τ σ F hr radius regularity clearance anchorCap visitorCap z.1 j
    have hFitRestrict : ∀ᵐ a ∂K.restrict T, FitsAnchor D τ σ F z.1 j a :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hFit
    have hPass : ∀ᵐ a ∂K.withDensity w, FitsAnchor D τ σ F z.1 j a ∧ a ∈ T := by
      rw [hwT, withDensity_indicator hT]
      exact (withDensity_absolutelyContinuous _ _).ae_le (hFitRestrict.and (ae_restrict_mem hT))
    rw [hLaw]
    exact Measure.ae_smul_measure hPass _


/-- The confinement part of the recorded survivor test is at the
observed anchor of the same physical arm. -/
theorem CanonicalSubperiodPair.projected_mem_confined_of_allowed {Ω : Type*} [MeasurableSpace Ω]
    (D' : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (ω : Ω) (frozen : FrozenArm F → Arm) (j : RemainingArm F) (a : Arm)
    (hFit : FitsAnchor D' τ σ F ω j a)
    (hAllowed : a ∈ (D'.dynamicGeometry baseline).allowedArms Finset.univ F D'.markPosition fill (ω, frozen) j) :
    openArmPinnedSamplePath b.side D'.duration a.2 ∈
      deletionArmConfined b.side (observedAnchor D' τ σ F ω j) (10 * D'.r) := by
  let C := (D'.dynamicGeometry baseline).recordedContext ω F (D'.markPosition ω) fill frozen
  let q := (a, D'.markPosition ω j.val.1 j.val.2)
  have hPass : ¬ C.initialArmBad q := (hAllowed (Finset.mem_univ _)).1
  have hConf : ¬ C.armUnconfined a := fun h ↦ hPass (Or.inr (Or.inl h))
  have hLift : a.2.2.2 ∈ openArmConfined D'.duration a.2.1 a.2.2.1 (10 * D'.r) := by
    change ¬ a.2.2.2 ∉ openArmConfined D'.duration a.2.1 a.2.2.1 (10 * D'.r) at hConf
    exact not_not.mp hConf
  intro s
  rw [openArmPinnedSamplePath_apply, ← hFit.2]
  exact torusDistance_projected_leg_le_of_confined b.side hLift s

private def wholeSubperiod : OpenArmCutInterval := ⟨0, 1, zero_lt_one⟩

/-- Both ends of a physical subperiod edge run on the same full clock. -/
def canonicalSubperiodMutualTimes (r : ℝ) : OpenArmComparisonTimes :=
  wholeSubperiod.comparisonTimes wholeSubperiod r

theorem canonicalSubperiodMutualTimes_ae_overlap (r : ℝ) :
    ∀ᵐ s ∂(canonicalSubperiodMutualTimes r).phase, ∃ n, s ∈ (canonicalSubperiodMutualTimes r).overlap n :=
  (wholeSubperiod.phase_ae_overlap_zero wholeSubperiod r).mono fun _ h ↦ ⟨0, h⟩

set_option maxHeartbeats 1700000 in
include hr in
/-- Edge-measure estimate shared by the closed and split terminal product
laws. The survivor confinement and cutoff distance give the common chart. -/
theorem integral_canonicalSubperiodPair_deficit_le_of_projected {J : Type*} [Fintype J]
    (k : Edge τ σ F) (ν : RemainingArm F → Measure Arm) [∀ i, IsProbabilityMeasure (ν i)]
    (pin : RemainingArm F → LabelledEndpoints ⟨1, b.side⟩) (anchor : RemainingArm F → Torus b.side)
    (hDist : torusDistance b.side (anchor (left τ σ F k)) (anchor (right τ σ F k)) ≤ 21 * radius)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2)
    (good : RemainingArm F → Set (ConfigurationPath 1 b.side))
    (hGood : ∀ j, MeasurableSet (good j))
    (hDom : ∀ i : ends τ σ F k, (ν i).map readPath ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, b.side⟩ r (pin i))
    (hGoodAE : ∀ i : ends τ σ F k, ∀ᵐ a ∂ν i,
      readPath a ∈ good i ∧ readPath a ∈ deletionArmConfined b.side (anchor i) (10 * radius))
    (q : J → Time × Time) {δ var : ℝ} (hδ : 0 ≤ δ) (hVarPos : 0 < var)
    (hVar : ∀ j, var ≤ (legVariance r (q j).1 : ℝ) ∨ var ≤ (legVariance r (q j).2 : ℝ))
    (hCover : (good (left τ σ F k) ×ˢ good (right τ σ F k)) ∩
      openArmCanonicalContact b.side (canonicalSubperiodMutualTimes r).overlap (confinementRange v) ⊆
      ⋃ m, deletionArmPairBall b.side (q m) δ) :
    (∫ a, deficit τ σ F v r k (fun i ↦ a i.val) ∂Measure.pi ν) ≤
      (Fintype.card J : ℝ) * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * var))⁻¹) ^ 3) := by
  let l := left τ σ F k
  let j := right τ σ F k
  let aL := leftEnd τ σ F k
  let aR := rightEnd τ σ F k
  let μ (i : RemainingArm F) := (ν i).map readPath
  let C := deletionArmConfined b.side (anchor l) (31 * radius)
  let G (i : RemainingArm F) := good i ∩ C
  have hRead : Measurable readPath := (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd
  have hμ (i : RemainingArm F) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).mpr (inferInstance : IsProbabilityMeasure (ν i))
  have hG (i : RemainingArm F) : MeasurableSet (G i) :=
    (hGood i).inter (measurableSet_deletionArmConfined _ _ _)
  have hChart (i : RemainingArm F) (hi : torusDistance b.side (anchor l) (anchor i) ≤ 21 * radius) :
      deletionArmConfined b.side (anchor i) (10 * radius) ⊆ C := by
    intro γ hγ s
    have h := torusDistance_triangle b.side (anchor l) (anchor i) (γ s 0)
    linarith only [h, hi, hγ s]
  have hRadius : 0 ≤ radius := by
    have h : 0 ≤ torusDistance b.side (anchor l) (anchor j) := Real.sqrt_nonneg _
    linarith only [h, hDist]
  have hSelf : torusDistance b.side (anchor l) (anchor l) ≤ 21 * radius := by
    simpa [torusDistance] using (show 0 ≤ 21 * radius by positivity)
  have hSupport (i : ends τ σ F k)
      (hi : torusDistance b.side (anchor l) (anchor i) ≤ 21 * radius) :
      ∀ᵐ γ ∂μ i, γ ∈ G i := by
    refine (ae_map_iff hRead.aemeasurable (hG i)).mpr ?_
    filter_upwards [hGoodAE i] with a ha
    exact ⟨ha.1, hChart i hi ha.2⟩
  let φ (a : RemainingArm F → Arm) := (readPath (a l), readPath (a j))
  have hφ : Measurable φ := (hRead.comp (measurable_pi_apply l)).prodMk (hRead.comp (measurable_pi_apply j))
  have hIndep : iIndepFun (fun (i : RemainingArm F) (a : RemainingArm F → Arm) ↦ a i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hI : (readPath ∘ fun a : RemainingArm F → Arm ↦ a l) ⟂ᵢ[Measure.pi ν]
      (readPath ∘ fun a : RemainingArm F → Arm ↦ a j) :=
    (hIndep.indepFun (left_ne_right τ σ F k)).comp hRead hRead
  have hMap : (Measure.pi ν).map φ = (μ l).prod (μ j) := by
    change (Measure.pi ν).map (fun a ↦ ((readPath ∘ fun a ↦ a l) a, (readPath ∘ fun a ↦ a j) a)) = _
    rw [hI.map_prod_eq_prod_map_map (hRead.comp (measurable_pi_apply l)).aemeasurable
      (hRead.comp (measurable_pi_apply j)).aemeasurable,
      ← Measure.map_map hRead (measurable_pi_apply l), ← Measure.map_map hRead (measurable_pi_apply j),
      (measurePreserving_eval ν l).map_eq, (measurePreserving_eval ν j).map_eq]
  let times := canonicalSubperiodMutualTimes r
  have := times.sfinite_phase
  have hMeas := measurable_openArmCanonicalPairDeficit b.side v times.closed_overlap times.phase
  have hPair : (∫ a, deficit τ σ F v r k (fun i ↦ a i.val) ∂Measure.pi ν) =
      ∫ γ, openArmCanonicalPairDeficit b.side v times.overlap times.phase γ ∂(μ l).prod (μ j) := by
    rw [← hMap, integral_map hφ.aemeasurable hMeas.aestronglyMeasurable]
    rfl
  rw [hPair]
  exact integral_mutualDeficit_le_of_pinned_domination hr hr (pin l) (pin j) _ _
    (hDom aL) (hDom aR) (anchor l) hSide (G l) (G j) (hG l) (hG j)
    inter_subset_right inter_subset_right (hSupport aL hSelf) (hSupport aR hDist)
    v times (canonicalSubperiodMutualTimes_ae_overlap r) q hδ hVarPos hVar
    (fun _ h ↦ hCover ⟨⟨h.1.1.1, h.1.2.1⟩, h.2⟩)


set_option maxHeartbeats 2000000 in
/-- The exact closed cutoff edge mean on a nondegenerate accepted fibre.
The chart is centered at the first observed anchor, and the 21-radius
cutoff and the 10-radius arm tests give a common radius of 31. -/
theorem integral_canonicalSubperiodCutoffEndpointModel_deficit_le {J : Type*} [Fintype J]
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F)
    (k : Edge τ σ F) (hk : k ∈ (cutModel e).edges)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2)
    (good : RemainingArm F → Set (ConfigurationPath 1 b.side))
    (hGood : ∀ j, MeasurableSet (good j))
    (q : J → Time × Time) {δ var : ℝ} (hδ : 0 ≤ δ) (hVarPos : 0 < var)
    (hVar : ∀ j, var ≤ (legVariance r (q j).1 : ℝ) ∨ var ≤ (legVariance r (q j).2 : ℝ))
    (hCover : (good (left τ σ F k) ×ˢ good (right τ σ F k)) ∩
      openArmCanonicalContact b.side (canonicalSubperiodMutualTimes r).overlap (confinementRange v) ⊆
      ⋃ m, deletionArmPairBall b.side (q m) δ) :
    let p (j : RemainingArm F) := (e, u (canonicalSubperiodRemainingPair b F j))
    let z (j : RemainingArm F) := canonicalSubperiodArmRecord b F (p j)
    (∀ j : ends τ σ F k, canonicalSubperiodArmHeat b r τ σ e.1.1 j.val.val (p j).2 *
      (2 : ℝ≥0∞)⁻¹ ≤ density j (p j)) →
    (∀ (j : ends τ σ F k) (a : Arm), FitsAnchor D τ σ F (z j).1 j a →
      a ∈ ((D).dynamicGeometry baseline).allowedArms Finset.univ F (D).markPosition fill (z j) j →
      readPath a ∈ good j) →
    (∫ a, deficit τ σ F v r k (fun j ↦ a j.val) ∂(cutModel e).sample u) ≤
      (Fintype.card J : ℝ) * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * var))⁻¹) ^ 3) := by
  intro p z hFraction hPhysical
  let ν (i : RemainingArm F) := accepted i (p i)
  let pin (i : RemainingArm F) :=
    subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) i.val (z i).1
  let anchor (i : RemainingArm F) := observedAnchor D τ σ F (z i).1 i
  have (i : RemainingArm F) : IsProbabilityMeasure (ν i) := inferInstanceAs
    (IsProbabilityMeasure (accepted i (p i)))
  have hDist : torusDistance b.side (anchor (left τ σ F k)) (anchor (right τ σ F k)) ≤ 21 * radius := by
    change k ∈ cutoffEdges D τ σ F (canonicalSubperiodArmRecord b F (e, 0)).1 at hk
    exact ((mem_cutoffEdges D τ σ F _ k).mp hk).1
  have hSample : (cutModel e).sample u = Measure.pi ν := rfl
  have hDom (i : ends τ σ F k) := canonicalSubperiodAcceptedArm_projected_domination
    b v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill i (p i) (hFraction i)
  rw [hSample]
  refine integral_canonicalSubperiodPair_deficit_le_of_projected b v hr τ σ F radius k ν pin anchor hDist
    hSide good hGood (fun i ↦ (hDom i).1) ?_ q hδ hVarPos hVar hCover
  intro i
  filter_upwards [(hDom i).2] with a ha
  exact ⟨hPhysical i a ha.1 ha.2, CanonicalSubperiodPair.projected_mem_confined_of_allowed
    b τ σ F baseline fill D (z i).1 (z i).2 i a ha.1 ha.2⟩

end
end BoseEinstein
