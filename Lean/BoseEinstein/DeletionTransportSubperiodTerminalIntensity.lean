import BoseEinstein.DeletionTransportTerminalIntensityPipeline

/-! # Terminal intensity calibration on the actual subperiod branches -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OpenArmSubperiodFreezeData
open scoped Classical ENNReal
open private integral_bounded_on_liftedBranch phaseZeroCount phaseZeroCount_eq
  localNumber_relabelConfiguration measurable_canonicalSubperiodDiameterLoss
  measurable_canonicalSubperiodShortFreezeLoss from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
open private integrable_terminalCountDensity from BoseEinstein.DeletionTransportTerminalIntensityPipeline

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Label" => Fin b.particles
local notation "Perm" => Equiv.Perm Label
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Record" => OpenArmPhysicalFreezeRecord Label (Label × Fin 2) b.side

/-- The exact lift preserves the normalized absolute terminal population
error, since the local number is invariant under the two-cut relabeling. -/
theorem integral_abs_canonicalSubperiodLocalDensity_sub_eq {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hElapsed : l + r = T.val⁻¹ / 2) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hVol : 0 < (volume : Measure (Torus b.side)).real A) (e : ℝ) :
    let V := (volume : Measure (Torus b.side)).real A
    (∫ p : Lift, |(localNumber A p.1.1.2 : ℝ) / V - e| ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫ p, |canonicalTerminalCount b A (fun _ ↦ univ) p / V - e| ∂canonicalLoopMeasure b v T := by
  intro V
  let g (n : ℕ) := |(n : ℝ) / V - e|
  let f (w : Perm × Configuration b) := g (localNumber A w.2)
  let err (p : Lift) := g (localNumber A p.1.1.2)
  have hf : Measurable f := (measurable_of_countable g).comp
    ((measurable_localNumber hA).comp measurable_snd)
  have hBound (w : Perm × Configuration b) : ‖f w‖ ≤ (b.particles : ℝ) / V + |e| := by
    have hw : localNumber A w.2 ≤ b.particles :=
      (localNumber_le_card A w.2).trans_eq (Fintype.card_fin b.particles)
    change ‖|(localNumber A w.2 : ℝ) / V - e|‖ ≤ _
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hw) hVol.le
  have hErr (τ σ : Perm) : Integrable err (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) :=
    integral_bounded_on_liftedBranch b v hl hr τ σ ((measurable_of_countable g).comp
      ((measurable_localNumber hA).comp measurable_fst.fst.snd))
      (fun p ↦ hBound (τ, p.1.1.2))
  have hLaw := canonicalSubperiodBranchAverage_markConfiguration b v T hl hr hElapsed f hf _ hBound
  have hLift (τ σ : Perm) (p : Lift) : f (τ.symm * σ, relabelConfiguration b τ p.1.1.2) = err p := by
    simp only [f, err, localNumber_relabelConfiguration b A]
  have hClosed (p : CanonicalLoopSample b) : f (p.1, p.2.1.2) =
      |canonicalTerminalCount b A (fun _ ↦ univ) p / V - e| := by
    have hCount : (localNumber A p.2.1.2 : ℝ) = canonicalTerminalCount b A (fun _ ↦ univ) p := by
      simpa only [phaseZeroCount, mem_univ, Finset.filter_true, localNumber] using
        phaseZeroCount_eq b A (fun _ ↦ univ) p
    simp only [f, g, hCount]
  simp_rw [hLift, hClosed] at hLaw
  exact (canonicalSubperiodBranchAverage_eq_integral b v T hr err hErr).symm.trans hLaw

variable (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap

variable {Ω : Type*} [ambient : MeasurableSpace Ω]
variable (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Calibrate the unmarked subperiod intensity using the exact lifted
closed marginal. The measured diameter and freeze losses are the two
physical branch averages. The measured selection loss is incurred only
among local short paths still present after freezing. -/
theorem canonicalSubperiodEndpointIntensity_error_of_branchLosses
    {m : MeasurableSpace Ω} (hm : m ≤ ambient) {l : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hElapsed : l + r = T.val⁻¹ / 2) (baseline : Record)
    {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    (read : Ω → Lift)
    (hRead : @MeasurePreserving Ω _ ambient _ read ν (canonicalSubperiodLiftedMeasure b v T l hr))
    (retained recorded labels : Ω → Finset Label)
    (f : Ω → Label → Torus b.side → ℝ) (q : Label → Ω → ℝ)
    {e selectionError ε : ℝ} {n : ℕ} (hε : 0 ≤ ε)
    (hRetained : @Measurable Ω ℕ ambient _ (fun ω ↦ (retained ω).card)) :
    let V := (volume : Measure (Torus b.side)).real A
    let present ω := localCellLabels A (read ω).1.1.2
    let short ω := canonicalSubperiodShortTerminalMarks b D A (read ω)
    let frozen ω := ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition (read ω)
    let p i ω := if i ∈ labels ω then ∫ x in A, f ω i x else 0
    @Measurable Ω ℕ ambient _ (fun ω ↦ ((short ω \ frozen ω) ∩ recorded ω).card) →
    (∀ᵐ ω ∂ν, retained ω ⊆ present ω ∧ ((short ω \ frozen ω) \ recorded ω) ⊆ retained ω) →
    (∫ ω, (((short ω \ frozen ω) ∩ recorded ω).card : ℝ) / V ∂ν) ≤ selectionError →
    (∀ i, Integrable (p i) ν) →
    (∀ᵐ ω ∂ν, (labels ω).card ≤ n ∧ ∀ i, |q i ω - p i ω| ≤ if i ∈ labels ω then ε else 0) →
    ν[(fun ω ↦ ((retained ω).card : ℝ) / V) | m] =ᵐ[ν] (fun ω ↦ (∑ i, q i ω) / V) →
    (∫ ω, |deletionEndpointIntensity (μ := volume) (labels ω) A 1 (f ω) - e| ∂ν) ≤
      (∫ p, |canonicalTerminalCount b A (fun _ ↦ univ) p / V - e| ∂canonicalLoopMeasure b v T) +
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A p : ℝ) / V) +
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A p : ℝ) / V) +
      selectionError + (n : ℝ) * ε / V := by
  intro V present short frozen p hRecorded hSets hSelection hp hCaps hConditional
  let : MeasurableSpace Ω := ambient
  let count (S : Ω → Finset Label) (ω : Ω) := ((S ω).card : ℝ) / V
  let R := count retained
  let L := count present
  let X := count (fun ω ↦ (short ω \ frozen ω) ∩ recorded ω)
  let dl := canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A
  let fl := canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A
  let d (p : Lift) := (dl p : ℝ) / V
  let u (p : Lift) := (fl p : ℝ) / V
  have hRI : Integrable R ν := integrable_terminalCountDensity ν retained hRetained hVol
  have hXI : Integrable X ν := integrable_terminalCountDensity ν _ hRecorded hVol
  have hLI : Integrable L ν := integrable_terminalCountDensity ν present
    ((measurable_localNumber hA).comp (measurable_fst.fst.snd.comp hRead.measurable)) hVol
  have hd := (measurable_of_countable (fun k : ℕ ↦ (k : ℝ) / V)).comp
    (measurable_canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap hA)
  have hu := (measurable_of_countable (fun k : ℕ ↦ (k : ℝ) / V)).comp
    (measurable_canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline hA)
  have hBound (s : Finset Label) : ‖(s.card : ℝ) / V‖ ≤ (b.particles : ℝ) / V := by
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ s).trans_eq (Fintype.card_fin b.particles))) hVol.le
  have hdI : Integrable (d ∘ read) ν :=
    Integrable.of_bound (hd.comp hRead.measurable).aestronglyMeasurable _ (ae_of_all _ fun ω ↦ hBound _)
  have huI : Integrable (u ∘ read) ν :=
    Integrable.of_bound (hu.comp hRead.measurable).aestronglyMeasurable _ (ae_of_all _ fun ω ↦ hBound _)
  have hPoint : ∀ᵐ ω ∂ν, L ω - R ω ≤ (d ∘ read) ω + (u ∘ read) ω + X ω := by
    filter_upwards [hSets] with ω hω
    have hs : short ω ⊆ present ω := Finset.filter_subset _ _
    have hD := Finset.card_sdiff_of_subset hs
    have hF := Finset.card_sdiff_add_card_inter (short ω) (frozen ω)
    have hX := Finset.card_sdiff_add_card_inter (short ω \ frozen ω) (recorded ω)
    have hKeep := Finset.card_le_card hω.2
    have hNat : (present ω).card ≤ (retained ω).card + (present ω \ short ω).card +
        (short ω ∩ frozen ω).card + ((short ω \ frozen ω) ∩ recorded ω).card := by omega
    have hReal := div_le_div_of_nonneg_right (Nat.cast_le.mpr hNat : (_ : ℝ) ≤ _) hVol.le
    simp only [Nat.cast_add, add_div] at hReal
    change L ω ≤ R ω + (d ∘ read) ω + (u ∘ read) ω + X ω at hReal
    linarith only [hReal]
  have hSub : R ≤ᵐ[ν] L := hSets.mono fun ω hω ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hω.1)) hVol.le
  have hLoss := integral_abs_terminalRetainedCount_sub_le hLI hLI hRI
    (integrable_const (0 : ℝ)) hdI huI hXI hSub
    (hPoint.mono fun _ h ↦ by simpa only [zero_add] using h) e
  simp only [sub_self, abs_zero, integral_zero, add_zero] at hLoss
  have hLocal : Measurable (fun z : Lift ↦ |(localNumber A z.1.1.2 : ℝ) / V - e|) :=
    (measurable_of_countable (fun k : ℕ ↦ |(k : ℝ) / V - e|)).comp
      ((measurable_localNumber hA).comp measurable_fst.fst.snd)
  have hLMap := integral_map (μ := ν) hRead.measurable.aemeasurable hLocal.aestronglyMeasurable
  have hDMap := integral_map (μ := ν) hRead.measurable.aemeasurable hd.aestronglyMeasurable
  have hUMap := integral_map (μ := ν) hRead.measurable.aemeasurable hu.aestronglyMeasurable
  rw [hRead.map_eq] at hLMap hDMap hUMap
  have hLObs : (∫ ω, |L ω - e| ∂ν) =
      ∫ p, |canonicalTerminalCount b A (fun _ ↦ univ) p / V - e| ∂canonicalLoopMeasure b v T :=
    hLMap.symm.trans (integral_abs_canonicalSubperiodLocalDensity_sub_eq b v T hl hr hElapsed hA hVol e)
  have hDObs : (∫ ω, (d ∘ read) ω ∂ν) = canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ d) :=
    hDMap.symm.trans ((canonicalSubperiodBranchAverage_eq_integral b v T hr d
      (fun τ σ ↦ integral_bounded_on_liftedBranch b v hl hr τ σ hd (fun _ ↦ hBound _))).symm)
  have hUObs : (∫ ω, (u ∘ read) ω ∂ν) = canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ u) :=
    hUMap.symm.trans ((canonicalSubperiodBranchAverage_eq_integral b v T hr u
      (fun τ σ ↦ integral_bounded_on_liftedBranch b v hl hr τ σ hu (fun _ ↦ hBound _))).symm)
  rw [hLObs, hDObs, hUObs] at hLoss
  have hCalibrated := deletionEndpointIntensity_integral_abs_sub_le ν hm R hRI labels q p
    (e := e) one_pos hVol hε hp hCaps (by simpa only [one_mul] using hConditional)
  have hEq (ω : Ω) : (∑ i, p i ω) = ∑ i ∈ labels ω, ∫ x in A, f ω i x := by
    simp only [p, ← Finset.sum_filter, Finset.filter_univ_mem]
  simp only [hEq, one_mul] at hCalibrated
  change _ ≤ _ + canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ d) +
    canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ u) + selectionError + (n : ℝ) * ε / V
  simpa only [deletionEndpointIntensity, one_mul] using
    hCalibrated.trans (add_le_add (hLoss.trans (add_le_add le_rfl hSelection)) le_rfl)

end
end BoseEinstein
