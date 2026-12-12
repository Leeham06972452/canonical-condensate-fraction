import BoseEinstein.CanonicalSubperiodPathHitMoment
import BoseEinstein.CanonicalSubperiodTerminalHomeSupport
import BoseEinstein.DeletionTransportSubperiodTerminalIntensity

/-! # Expected number of retained labels based at one physical home -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped Classical ENNReal

open private integral_bounded_on_liftedBranch phaseZeroCount phaseZeroCount_eq localNumber_relabelConfiguration
  from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Perm" => Equiv.Perm (Fin b.particles)
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "J" => CanonicalSubperiodFrozenStratum b
local notation "Paths" => CanonicalSubperiodPathSelectionSample b

private theorem integral_localNumber_canonicalSubperiodLiftedMeasure {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    (∫ p : Lift, (localNumber A p.1.1.2 : ℝ) ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      (b.particles : ℝ) / b.side.val ^ 3 * (volume : Measure (Torus b.side)).real A := by
  let f (w : Perm × Configuration b) : ℝ := localNumber A w.2
  let n (p : Lift) : ℝ := localNumber A p.1.1.2
  have hN : Measurable (fun x : Configuration b ↦ (localNumber A x : ℝ)) :=
    (measurable_of_countable (fun z : ℕ ↦ (z : ℝ))).comp (measurable_localNumber hA)
  have hBound (w : Perm × Configuration b) : ‖f w‖ ≤ b.particles := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((localNumber_le_card A w.2).trans_eq (Fintype.card_fin b.particles))
  have hInt (τ σ : Perm) : Integrable n (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) :=
    integral_bounded_on_liftedBranch b v hl hr τ σ (hN.comp measurable_fst.fst.snd) (fun p ↦ hBound (τ, p.1.1.2))
  have hLaw := canonicalSubperiodBranchAverage_markConfiguration b v T hl hr ht f
    (hN.comp measurable_snd) _ hBound
  have hLift (τ σ : Perm) (p : Lift) : f (τ.symm * σ, relabelConfiguration b τ p.1.1.2) = n p := by
    simp only [f, n, localNumber_relabelConfiguration b A]
  have hClosed (p : CanonicalLoopSample b) : f (p.1, p.2.1.2) = canonicalTerminalCount b A (fun _ ↦ univ) p := by
    simpa only [f, phaseZeroCount, mem_univ, Finset.filter_true, localNumber] using
      phaseZeroCount_eq b A (fun _ ↦ univ) p
  simp_rw [hLift, hClosed] at hLaw
  rw [← canonicalSubperiodBranchAverage_eq_integral b v T hr n hInt, hLaw,
    integral_canonicalTerminalTotalCount b v T hZ hA]

variable (l : ℝ) {r : ℝ} (hr : 0 < r) (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "terminal" => OpenArmDynamicFreezeGeometry.terminalSet (OpenArmSubperiodFreezeData.dynamicGeometry D baseline)
  Finset.univ (OpenArmSubperiodFreezeData.markPosition D)
local notation "lift" => canonicalSubperiodLiftedMeasure b v T l hr

include fill in
set_option maxHeartbeats 1300000 in
/-- Every retained path mark at a given home lies in the physical reach
ball. A violation of the reach test would freeze its label in round zero. -/
theorem canonicalSubperiodPathHits_subset_homeReach_ae {m : ℕ} (hm : 0 < m) (site : Child m)
    (P : Measure Paths)
    (hSupport : ∀ H : J → Lift → Prop,
      (∀ j, ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
        {p | terminal p = j.2.val}, H j p) → ∀ᵐ p ∂P, H p.1 p.2.1) :
    ∀ᵐ p ∂P, canonicalSubperiodPathHitLabels b hm site univ p ⊆
      localCellLabels (subperiodTerminalHomeSupport b.side site radius) p.2.1.1.1.2 := by
  let A := subperiodTerminalHomeSupport b.side site radius
  let H (j : J) (p : Lift) := terminal p = j.2.val ∧
    ∀ i ∉ j.2.val, torusDistance b.side (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 0) (p.1.1.2 i) ≤ 6 * radius
  have hH (j : J) : ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      {p | terminal p = j.2.val}, H j p := by
    have hTerm : MeasurableSet {p : Lift | terminal p = j.2.val} :=
      (dynamicGeometry D baseline).measurableSet_terminalSet_eq (Finset.mem_powerset.mp j.2.property)
        (markPosition D) (measurable_markPositions D) fill
    have hAC : canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2 ≪
        (subperiodOuterRecordLaw b l) ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr j.1.1 j.1.2) :=
      withDensity_absolutelyContinuous _ _
    have hFits := canonicalSubperiodRecordFits_ae b hr j.1.1 j.1.2 radius regularity clearance anchorCap visitorCap _ _ hAC
    filter_upwards [ae_restrict_mem hTerm, ae_restrict_of_ae hFits] with p hp hFit
    refine ⟨hp, fun i hi ↦ ?_⟩
    let sample (k : Fin b.particles) (d : Fin 2) := (p.2 (k, d), markPosition D p.1 k d)
    let C := (dynamicGeometry D baseline).context p.1 sample
    have hFinal : i ∉ C.rules.final Finset.univ sample := by
      have h : i ∉ terminal p := fun h ↦ hi (hp ▸ h)
      unfold OpenArmDynamicFreezeGeometry.terminalSet at h
      rw [(dynamicGeometry D baseline).final_eq_context] at h
      exact h
    apply le_of_not_gt
    intro hFar
    have hAnchor : openArmPhysicalAnchor b.side (sample i 0).1 =
        canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 0 := hFit.anchor i 0
    have hTest : C.endpointFar (sample i 0).1 (sample i 0).2 := by
      change 6 * radius < torusDistance b.side (openArmPhysicalAnchor b.side (sample i 0).1) (p.1.1.2 i)
      rwa [hAnchor]
    exact hFinal (C.rules.frozenAt_subset_final Finset.univ sample 0
      (C.rules.mem_initial.mpr ⟨Finset.mem_univ i, Or.inl ⟨0, Or.inr (Or.inr (Or.inl hTest))⟩⟩))
  filter_upwards [hSupport H hH] with p hp
  intro i hi
  simp only [canonicalSubperiodPathHitLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨hFree, _, hHome, _⟩ := hi
  have hF : i ∉ p.1.2.val := fun h ↦ hFree (subset_subperiodSplitRecordedMarkSet b p.1.2.val p.2.2 h)
  have hReach := hp.2 i hF
  have hAnchor := sparseField_torusMeshCell_dist_center_le b.side hm site ((torusRouteHome_eq_iff b.side hm _ site).mp hHome)
  apply (mem_localCellLabels _ _ _).mpr
  change torusDistance b.side (torusMeshCenter b.side site) (p.2.1.1.1.2 i) ≤ 6 * radius + torusMeshWidth b.side m
  exact (torusDistance_triangle b.side _ (canonicalSubperiodSegmentAnchor p.1.1.1 p.1.1.2 p.2.1.1 i 0) _).trans
    (by linarith only [hAnchor, hReach])

set_option maxHeartbeats 1050000 in
/-- The home-count replacement cost is controlled by the canonical density
times the volume of a single reach ball. -/
theorem sum_integral_canonicalSubperiodTerminalHomeCount_le
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRadius : 0 ≤ radius) (q : ℝ) {m : ℕ} (hm : 0 < m) (site : Child m)
    (P : Measure Paths) [IsProbabilityMeasure P]
    (hPath : MeasurePreserving (canonicalSubperiodPathSelectionPath b) P lift)
    (hSelected : MeasurePreserving (canonicalSubperiodPathSelectionSelected b) P
      (canonicalSubperiodSelectedLaw b v T l hr radius regularity clearance anchorCap visitorCap baseline fill q))
    (hSupport : ∀ H : J → Lift → Prop,
      (∀ j, ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
        {p | terminal p = j.2.val}, H j p) → ∀ᵐ p ∂P, H p.1 p.2.1) :
    (∑ k : CanonicalSubperiodTerminalCellIndex b m, ∫ e, ∑ a : k.2.1,
      if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site
        then (1 : ℝ) else 0
      ∂(canonicalSubperiodPairFibreWeight b v T k.1 • canonicalSubperiodTerminalCellMarginal v l hr radius regularity
        clearance anchorCap visitorCap baseline fill q hm k)) ≤
      ((b.particles : ℝ) / b.side.val ^ 3) * (4 * Real.pi * (6 * radius + torusMeshWidth b.side m) ^ 3) := by
  rw [sum_integral_canonicalSubperiodTerminalHomeCount_eq_path b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl q hm site P hSelected]
  let A := subperiodTerminalHomeSupport b.side site radius
  let n (p : Lift) : ℝ := localNumber A p.1.1.2
  have hA : MeasurableSet A := measurableSet_deletionTorusExclusionBall _ _ _
  have hN : Measurable n := (measurable_of_countable (fun z : ℕ ↦ (z : ℝ))).comp
    ((measurable_localNumber hA).comp measurable_fst.fst.snd)
  have hI : Integrable (n ∘ canonicalSubperiodPathSelectionPath b) P := by
    apply Integrable.of_bound (hN.comp hPath.measurable).aestronglyMeasurable (b.particles : ℝ)
    filter_upwards with p
    change ‖(localNumber A p.2.1.1.1.2 : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (localNumber A p.2.1.1.1.2))]
    exact Nat.cast_le.mpr ((localNumber_le_card A p.2.1.1.1.2).trans_eq (Fintype.card_fin b.particles))
  have hHitsI : Integrable (fun p ↦ ((canonicalSubperiodPathHitLabels b hm site univ p).card : ℝ)) P := by
    apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ ↦ (z : ℝ))).comp
      (measurable_canonicalSubperiodPathHitLabels_card b hm site MeasurableSet.univ)).aestronglyMeasurable (b.particles : ℝ)
    filter_upwards with p
    change ‖((canonicalSubperiodPathHitLabels b hm site univ p).card : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (canonicalSubperiodPathHitLabels b hm site univ p).card)]
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles))
  have hLe := integral_mono_ae hHitsI hI
    ((canonicalSubperiodPathHits_subset_homeReach_ae b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill hm site P hSupport).mono fun p hp ↦ Nat.cast_le.mpr (Finset.card_le_card hp))
  have hRead := integral_map hPath.measurable.aemeasurable (μ := P) hN.aestronglyMeasurable
  rw [hPath.map_eq] at hRead
  have hReach : 0 ≤ 6 * radius + torusMeshWidth b.side m := by
    unfold torusMeshWidth
    exact add_nonneg (mul_nonneg (by norm_num) hRadius) (div_nonneg b.side.property.le (Nat.cast_nonneg _))
  calc
    _ ≤ ∫ p, n (canonicalSubperiodPathSelectionPath b p) ∂P := hLe
    _ = ((b.particles : ℝ) / b.side.val ^ 3) * (volume : Measure (Torus b.side)).real A :=
      hRead.symm.trans (integral_localNumber_canonicalSubperiodLiftedMeasure b v T hl hr ht hZ hA)
    _ ≤ _ := mul_le_mul_of_nonneg_left (volume_deletionTorusExclusionBall_le b.side _ hReach)
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg b.side.property.le _))

set_option maxHeartbeats 850000 in
/-- The canonical diagonal expansion supplies the supported coupling for
the one-home count bound. -/
theorem sum_integral_canonicalSubperiodTerminalHomeCount_le_of_splitDeficits
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hqHalf : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (τ σ : Perm) (F : Finset (Fin b.particles)) (i : Fin b.particles) (hi : i ∉ F)
      (x : Torus b.side), SubperiodSplitDeficitBoundAE b i v l hr τ σ F hi radius regularity clearance
        anchorCap visitorCap baseline fill ε x x)
    {m : ℕ} (hm : 0 < m) (site : Child m) :
    (∑ k : CanonicalSubperiodTerminalCellIndex b m, ∫ e, ∑ a : k.2.1,
      if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site
        then (1 : ℝ) else 0
      ∂(canonicalSubperiodPairFibreWeight b v T k.1 • canonicalSubperiodTerminalCellMarginal v l hr radius regularity
        clearance anchorCap visitorCap baseline fill q hm k)) ≤
      ((b.particles : ℝ) / b.side.val ^ 3) * (4 * Real.pi * (6 * radius + torusMeshWidth b.side m) ^ 3) := by
  obtain ⟨P, hP, hPath, hSelected, _, hSupport⟩ := exists_canonicalSubperiodPathSelectionLaw_supported b v T l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl ht hZ hRadius hRange hε hq hqHalf hScale hqSmall hSplit
  let _ := hP
  exact sum_integral_canonicalSubperiodTerminalHomeCount_le b v T l hr radius regularity clearance anchorCap
    visitorCap baseline fill hl ht hZ hRadius q hm site P hPath hSelected hSupport

end
end BoseEinstein
