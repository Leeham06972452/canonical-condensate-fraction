import BoseEinstein.OpenArmSubperiodFreezeLoss
import BoseEinstein.OpenArmCanonicalFrozenMarkPrior
import BoseEinstein.LocalNumberTail

/-! # Quantitative freezing loss for the closed canonical subperiod lifts -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set Filter OpenArmSubperiodFreezeData
open OAI.HardSphere (ConfigurationPath)
open OAI.HardSphere.Wiener (Time)
open scoped Classical ENNReal

noncomputable section

abbrev CanonicalSubperiodArmArray (b : Box) :=
  SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → CanonicalSubperiodLift b)

/-- Use the original closed mark position for each side of the sampled
bridge. The lifted arm carries the corresponding winding and noise. -/
def canonicalSubperiodFreezeSample (b : Box) (p : CanonicalSubperiodArmArray b) :
    FreezeSample (SubperiodOuterRecord b) (Fin b.particles) b.side :=
  (p.1, fun i s ↦ (p.2 (i, s), p.1.1.2 i))

set_option synthInstance.maxSize 512 in
theorem measurable_canonicalSubperiodFreezeSample (b : Box) : Measurable (canonicalSubperiodFreezeSample b) := by
  have hRecord : Measurable (fun (p : CanonicalSubperiodArmArray b) (i : Fin b.particles) (s : Fin 2) ↦
      (p.2 (i, s), p.1.1.2 i)) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦ ?_
    exact ((measurable_pi_apply (i, s)).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst.fst.snd)
  exact measurable_fst.prodMk hRecord

private def liftFitsAt (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2)
    (p : SubperiodOuterRecord b × CanonicalSubperiodLift b) : Prop :=
  let e := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j p.1
  p.2.1 = subperiodCanonicalAnchorTag τ σ j ∧
    localTorusPositionProject b.side p.2.2.1 = e.1 0 ∧
    localTorusPositionProject b.side p.2.2.2.1 = e.2 0 ∧
    ∀ k : Fin 3, p.2.2.2.2 k 0 = 0 ∧ p.2.2.2.2 k 1 = 0

private theorem measurableSet_liftFitsAt (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) : MeasurableSet {p | liftFitsAt b τ σ j p} := by
  let Z := SubperiodOuterRecord b × CanonicalSubperiodLift b
  let e (p : Z) := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j p.1
  have he : Measurable e := (measurable_subperiodOuterArmEndpoint b τ σ _ j).comp measurable_fst
  have hTag : MeasurableSet {p : Z | p.2.1 = subperiodCanonicalAnchorTag τ σ j} :=
    measurableSet_eq_fun measurable_snd.fst measurable_const
  have hStart : MeasurableSet {p : Z | localTorusPositionProject b.side p.2.2.1 = (e p).1 0} :=
    measurableSet_eq_fun ((continuous_localTorusPositionProject b.side).measurable.comp measurable_snd.snd.fst)
      ((measurable_pi_apply 0).comp he.fst)
  have hEnd : MeasurableSet {p : Z | localTorusPositionProject b.side p.2.2.2.1 = (e p).2 0} :=
    measurableSet_eq_fun ((continuous_localTorusPositionProject b.side).measurable.comp measurable_snd.snd.snd.fst)
      ((measurable_pi_apply 0).comp he.snd)
  have hNoise : MeasurableSet {p : Z | ∀ k : Fin 3, p.2.2.2.2 k 0 = 0 ∧ p.2.2.2.2 k 1 = 0} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    have hm (s : Time) : Measurable (fun p : Z ↦ p.2.2.2.2 k s) :=
      (continuous_eval_const s).measurable.comp ((measurable_pi_apply k).comp measurable_snd.snd.snd.snd)
    exact (measurableSet_eq_fun (hm 0) measurable_const).inter (measurableSet_eq_fun (hm 1) measurable_const)
  exact hTag.inter (hStart.inter (hEnd.inter hNoise))

private theorem liftFitsAt_ae (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) (z : SubperiodOuterRecord b) :
    ∀ᵐ a ∂canonicalSubperiodLiftKernel b hr τ σ j z, liftFitsAt b τ σ j (z, a) := by
  let e := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j z
  rw [canonicalSubperiodLiftKernel, Kernel.comap_apply, openArmTaggedLiftedPinnedKernel,
    Kernel.map_apply _ measurable_prodMk_left]
  apply (ae_map_iff measurable_prodMk_left.aemeasurable
    ((measurableSet_liftFitsAt b τ σ j).preimage measurable_prodMk_left)).mpr
  filter_upwards [openArmLiftedPinnedKernel_pins_ae b.side hr e,
    openArmLiftedPinnedKernel_noise_endpoints_ae b.side hr e] with a ha hp
  exact ⟨rfl, ha.1, ha.2, hp⟩

/-- The true tagged lifted kernels satisfy all of the deterministic
record compatibility conditions under the canonical weighted law. -/
theorem canonicalSubperiodRecordFits_ae (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (ν : Measure (SubperiodOuterRecord b)) (μ : Measure (CanonicalSubperiodArmArray b))
    (hAC : μ ≪ ν ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)) :
    ∀ᵐ p ∂μ, (canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap).RecordFits
      (fun s ↦ (subperiodCanonicalAssignment τ σ s).symm) (canonicalSubperiodFreezeSample b p) := by
  let K := openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)
  have hGood : ∀ᵐ p : CanonicalSubperiodArmArray b ∂ν ⊗ₘ K,
      ∀ j, liftFitsAt b τ σ j (p.1, p.2 j) := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j ↦ ?_
      let read (p : CanonicalSubperiodArmArray b) := (p.1, p.2 j)
      have hm : Measurable read := measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
      exact hm (measurableSet_liftFitsAt b τ σ j)
    · filter_upwards with z
      rw [ae_all_iff]
      intro j
      change ∀ᵐ a ∂Measure.pi (fun j ↦ canonicalSubperiodLiftKernel b hr τ σ j z),
        liftFitsAt b τ σ j (z, a j)
      exact (measurePreserving_eval (fun j ↦ canonicalSubperiodLiftKernel b hr τ σ j z) j).quasiMeasurePreserving.ae
        (liftFitsAt_ae b hr τ σ j z)
  filter_upwards [hAC.ae_le hGood] with p hp
  refine ⟨fun i s ↦ (hp (i, s)).1, ?_, ?_, fun _ _ ↦ rfl, fun j ↦ (hp j).2.2.2⟩
  · intro i s
    have h := (hp (i, s)).2.1
    rw [subperiodOuterArmEndpoint_canonical] at h
    exact h
  · intro i s
    have h := (hp (i, s)).2.2.1
    rw [subperiodOuterArmEndpoint_canonical] at h
    exact h

/-- The short closed marks in a terminal region before freezing. -/
def canonicalSubperiodShortTerminalMarks (b : Box)
    (D : OpenArmSubperiodFreezeData (SubperiodOuterRecord b) (Fin b.particles) (Fin b.particles) b.side)
    (Q : Set (Torus b.side)) (p : CanonicalSubperiodArmArray b) : Finset (Fin b.particles) :=
  (localCellLabels Q p.1.1.2).filter (fun i ↦ D.shortArmPair (canonicalSubperiodFreezeSample b p) i)

set_option synthInstance.maxSize 512 in
/-- On a closed canonical subperiod branch, the normalized freezing loss
is bounded by the bad-site probability times the reference density plus
the mean absolute error of the original physical occupancy. This is the
finite form needed for the terminal-mass comparison. -/
theorem integral_canonicalSubperiodFrozenLoss_le (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) {radius regularity clearance : ℝ} (hRadius : 0 < radius)
    (hClearance : clearance ≤ radius) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (ν : Measure (SubperiodOuterRecord b)) (μ : Measure (CanonicalSubperiodArmArray b)) [IsFiniteMeasure μ]
    (hAC : μ ≪ ν ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ))
    (z : Torus b.side) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hLocal : ∀ x ∈ Q, torusDistance b.side z x ≤ radius) {v : ℝ} (hv : 0 < v) (ρ : ℝ) :
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let cand := canonicalSubperiodShortTerminalMarks b D Q
    let bad : Set (CanonicalSubperiodArmArray b) := {p | ¬ D.SitePass (canonicalSubperiodFreezeSample b p) z}
    (∫ p, (((cand p) ∩ G.terminalSet Finset.univ D.markPosition p).card : ℝ) / v ∂μ) ≤
      ρ * μ.real bad + ∫ p, |(localNumber Q p.1.1.2 : ℝ) / v - ρ| ∂μ := by
  intro D G cand bad
  let sample := canonicalSubperiodFreezeSample b
  let occupancy (p : CanonicalSubperiodArmArray b) : ℝ := (localNumber Q p.1.1.2 : ℝ) / v
  have hSample : Measurable sample := measurable_canonicalSubperiodFreezeSample b
  have hTests := G.observedTests Prod.fst measurable_fst (Prod.snd ∘ sample) hSample.snd
  have hBad : MeasurableSet bad := (D.measurableSet_sitePass z).compl.preimage hSample
  have hOccMeas : Measurable occupancy := (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_localNumber hQ)).comp measurable_fst.fst.snd).div_const v
  have hOcc : Integrable occupancy μ := Integrable.of_bound hOccMeas.aestronglyMeasurable
    ((b.particles : ℝ) / v) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by dsimp [occupancy]; positivity)]
      apply div_le_div_of_nonneg_right _ hv.le
      exact_mod_cast (localNumber_le_card Q p.1.1.2).trans_eq (Fintype.card_fin b.particles))
  have hCand (i : Fin b.particles) : MeasurableSet {p | i ∈ cand p} := by
    simp only [cand, canonicalSubperiodShortTerminalMarks, Finset.mem_filter, localCellLabels,
      Finset.mem_univ, true_and]
    exact (((measurable_pi_apply i).comp measurable_fst.fst.snd) hQ).inter
      ((D.measurableSet_shortArmPair i).preimage hSample)
  have hDom : ∀ᵐ p ∂μ, ((cand p).card : ℝ) / v ≤ occupancy p := Eventually.of_forall fun p ↦ by
    apply div_le_div_of_nonneg_right _ hv.le
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (localCellLabels Q p.1.1.2))
  refine integral_openArmFrozenCount_le_occupancy hTests μ (fun _ ↦ Finset.univ) cand
    (fun _ ↦ MeasurableSet.const _) hCand hBad hv ?_ occupancy hOcc hDom ρ
  filter_upwards [canonicalSubperiodRecordFits_ae b hr τ σ radius regularity clearance anchorCap visitorCap ν μ hAC]
    with p hFits
  intro hGood i hi
  obtain ⟨hMem, hShort⟩ := Finset.mem_filter.mp hi
  have hQ' : p.1.1.2 i ∈ Q := by simpa [localCellLabels] using hMem
  exact D.not_mem_final_of_sitePass baseline hFits hr hRadius hClearance (not_not.mp hGood)
    Finset.univ (fun _ ↦ hLocal _ hQ') hShort

/-- The actual closed branch weight on the independent lifted arm
reference, at fixed original cut permutations. -/
def canonicalSubperiodLiftedBranchMeasure (b : Box) (w : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) : Measure (CanonicalSubperiodArmArray b) :=
  ((subperiodOuterRecordLaw b l) ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)).withDensity
    (fun p ↦ subperiodOuterHeat b l r τ σ p.1 * OpenArmFreezeContext.subperiodFreezeWeight
      (subperiodCanonicalAssignment τ σ) (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
      (subperiodOuterExterior b) w l r p)

set_option synthInstance.maxSize 512 in
private theorem map_canonicalSubperiodLiftedBranchMeasure (b : Box) (w : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) :
    (canonicalSubperiodLiftedBranchMeasure b w l hr τ σ).map
      (Prod.map id (openArmProjectTaggedArmArray b.side r)) =
    (fixedTwoCutLoopMeasure b w (l + r) τ σ).map
      (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ)) :=
  map_canonicalSubperiodLiftedLaw b w hl hr τ σ

set_option synthInstance.maxSize 512 in
private theorem canonicalSubperiodLiftedBranchMeasure_isFinite (b : Box) (w : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) :
    IsFiniteMeasure (canonicalSubperiodLiftedBranchMeasure b w l hr τ σ) := by
  let project : CanonicalSubperiodArmArray b → SubperiodOuterRecord b ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) :=
    Prod.map id (openArmProjectTaggedArmArray b.side r)
  have hProject : Measurable project := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
  have hMass := Measure.map_apply (μ := canonicalSubperiodLiftedBranchMeasure b w l hr τ σ)
    hProject MeasurableSet.univ
  rw [preimage_univ, show (canonicalSubperiodLiftedBranchMeasure b w l hr τ σ).map project = _ from
      map_canonicalSubperiodLiftedBranchMeasure b w hl hr τ σ,
    Measure.map_apply (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ
      (subperiodCanonicalAssignment τ σ)) MeasurableSet.univ, preimage_univ] at hMass
  have hTwo := congrArg (fun μ : Measure (LoopPathSample b) ↦ μ univ)
    (map_fixedTwoCutLoopMeasure b w (l + r) τ σ)
  rw [Measure.map_apply (loopSampleRelabelSecondCut b τ).measurable MeasurableSet.univ, preimage_univ,
    fixedPermutationLoopMeasure_univ b w (add_pos hl hr)] at hTwo
  exact ⟨by rw [← hMass, hTwo]; exact ENNReal.ofReal_lt_top⟩

set_option synthInstance.maxSize 512 in
/-- The terminal phase-zero occupancy of the lifted branch is exactly that
of the original fixed two-cut measure. -/
theorem map_canonicalSubperiodLiftedBranchMeasure_markConfiguration (b : Box) (w : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) :
    (canonicalSubperiodLiftedBranchMeasure b w l hr τ σ).map (fun p ↦ p.1.1.2) =
      (fixedTwoCutLoopMeasure b w (l + r) τ σ).map (fun p ↦ p.1.2) := by
  let project : CanonicalSubperiodArmArray b → SubperiodOuterRecord b ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) :=
    Prod.map id (openArmProjectTaggedArmArray b.side r)
  let mark (q : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) := q.1.1.2
  have hProject : Measurable project := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
  have hMark : Measurable mark := measurable_fst.fst.snd
  change (canonicalSubperiodLiftedBranchMeasure b w l hr τ σ).map (mark ∘ project) = _
  rw [← Measure.map_map hMark hProject, show (canonicalSubperiodLiftedBranchMeasure b w l hr τ σ).map project = _ from
      map_canonicalSubperiodLiftedBranchMeasure b w hl hr τ σ,
    Measure.map_map hMark (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ
      (subperiodCanonicalAssignment τ σ))]
  rfl

set_option synthInstance.maxSize 512 in
/-- The finite loss bound on the actual weighted canonical lifted branch.
The occupancy error can be pushed to the original phase-zero count law. -/
theorem integral_canonicalSubperiodLiftedBranchFrozenLoss_le (b : Box) (w : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    {radius regularity clearance : ℝ} (hRadius : 0 < radius) (hClearance : clearance ≤ radius)
    (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (z : Torus b.side) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hLocal : ∀ x ∈ Q, torusDistance b.side z x ≤ radius) {v : ℝ} (hv : 0 < v) (ρ : ℝ) :
    let μ := canonicalSubperiodLiftedBranchMeasure b w l hr τ σ
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let cand := canonicalSubperiodShortTerminalMarks b D Q
    let bad : Set (CanonicalSubperiodArmArray b) := {p | ¬ D.SitePass (canonicalSubperiodFreezeSample b p) z}
    (∫ p, (((cand p) ∩ G.terminalSet Finset.univ D.markPosition p).card : ℝ) / v ∂μ) ≤
      ρ * μ.real bad + ∫ p, |(localNumber Q p.1.2 : ℝ) / v - ρ| ∂fixedTwoCutLoopMeasure b w (l + r) τ σ := by
  intro μ D G cand bad
  let _ : IsFiniteMeasure μ := canonicalSubperiodLiftedBranchMeasure_isFinite b w hl hr τ σ
  have hAC : μ ≪ (subperiodOuterRecordLaw b l) ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ) :=
    withDensity_absolutelyContinuous _ _
  have h := integral_canonicalSubperiodFrozenLoss_le b hr τ σ (regularity := regularity) hRadius hClearance
    anchorCap visitorCap baseline (subperiodOuterRecordLaw b l) μ hAC z hQ hLocal hv ρ
  let error (x : Configuration b) := |(localNumber Q x : ℝ) / v - ρ|
  have he : Measurable error := (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_localNumber hQ)).div_const v |>.sub_const ρ).abs
  have hEq : (∫ p : CanonicalSubperiodArmArray b, error p.1.1.2 ∂μ) =
      ∫ p : LoopPathSample b, error p.1.2 ∂fixedTwoCutLoopMeasure b w (l + r) τ σ := by
    rw [← integral_map measurable_fst.fst.snd.aemeasurable he.aestronglyMeasurable,
      show μ.map (fun p ↦ p.1.1.2) = _ from map_canonicalSubperiodLiftedBranchMeasure_markConfiguration b w hl hr τ σ]
    exact integral_map measurable_fst.snd.aemeasurable he.aestronglyMeasurable
  exact h.trans_eq (congrArg (fun x ↦ ρ * μ.real bad + x) hEq)

end
end BoseEinstein
