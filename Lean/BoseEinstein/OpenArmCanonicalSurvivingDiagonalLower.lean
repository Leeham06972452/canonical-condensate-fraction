import BoseEinstein.OpenArmCanonicalSurvivingDiagonalCount
import BoseEinstein.CanonicalTerminalEligibleSupply

/-! # Canonical population and loss bounds for the surviving diagonal -/

namespace BoseEinstein

open MeasureTheory Set OpenArmSubperiodFreezeData
open BoseEinstein.MarkedSegment
open private canonicalSubperiodLiftedBranchMeasure_isFinite from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss
open private measurable_canonicalTerminalEligibleCount measurable_canonicalTerminalMarkedCount
  canonicalTerminalEligibleCount_le_marked from BoseEinstein.CanonicalTerminalLongMarkMass
open scoped Classical ENNReal

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Label" => Fin b.particles
local notation "Perm" => Equiv.Perm Label
local notation "Arm" => SubperiodSplitArm b
local notation "Record" => OpenArmPhysicalFreezeRecord Label (Label × Fin 2) b.side
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Cfg" => Configuration b

private theorem integral_bounded_on_liftedBranch {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : Perm) {f : Lift → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ p, ‖f p‖ ≤ M) :
    Integrable f (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) := by
  let _ := canonicalSubperiodLiftedBranchMeasure_isFinite b v hl hr τ σ
  exact Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

/-- Expectation over the exact two-cut weights of a quantity that still
depends on the two cut assignments. -/
def canonicalSubperiodBranchAverage (l : ℝ) {r : ℝ} (hr : 0 < r) (f : Perm → Perm → Lift → ℝ) : ℝ :=
  (canonicalSubperiodLiftedNormalization b v T).toReal *
    ∑ τ : Perm, ∑ σ : Perm, ∫ p, f τ σ p ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ

theorem canonicalSubperiodBranchAverage_eq_integral {l r : ℝ} (hr : 0 < r) (f : Lift → ℝ)
    (hf : ∀ τ σ : Perm, Integrable f (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ)) :
    canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ f) =
      ∫ p, f p ∂canonicalSubperiodLiftedMeasure b v T l hr := by
  rw [canonicalSubperiodBranchAverage, canonicalSubperiodLiftedMeasure, integral_smul_measure, smul_eq_mul]
  rw [integral_finsetSum_measure (fun τ _ ↦ integrable_finsetSum_measure.mpr fun σ _ ↦ hf τ σ)]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  rw [integral_finsetSum_measure (fun σ _ ↦ hf τ σ)]

/-- A bounded position-and-cycle observable can be taken on the lifted
branches using their original rooted labels, then pushed to the canonical
loop law with the exact closing permutation and phase-zero relabeling. -/
theorem canonicalSubperiodBranchAverage_markConfiguration {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hElapsed : l + r = T.val⁻¹ / 2) (f : Perm × Cfg → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    canonicalSubperiodBranchAverage b v T l hr
      (fun τ σ p ↦ f (τ.symm * σ, relabelConfiguration b τ p.1.1.2)) =
      ∫ p : CanonicalLoopSample b, f (p.1, p.2.1.2) ∂canonicalLoopMeasure b v T := by
  let C (p : CanonicalLoopSample b) := f (p.1, p.2.1.2)
  let W (τ σ : Perm) := (fixedTwoCutLoopMeasure b v (l + r) τ σ).map
    (fun p ↦ (τ.symm * σ, loopSampleRelabelSecondCut b τ p))
  let Nf := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let Z := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹
  have hEq : canonicalLoopMeasure b v T = Z • Nf • Nf • ∑ τ : Perm, ∑ σ : Perm, W τ σ := by
    unfold W
    rw [hElapsed]
    exact canonicalLoopMeasure_eq_twoCutSum b v T
  have hInt (τ σ : Perm) : Integrable C (W τ σ) := by
    have hMap : W τ σ = (fixedPermutationLoopMeasure b v (l + r) (τ.symm * σ)).map
        (fun p ↦ (τ.symm * σ, p)) := by
      let tag (p : LoopPathSample b) : CanonicalLoopSample b := (τ.symm * σ, p)
      have hTag : Measurable tag := measurable_const.prodMk measurable_id
      change (fixedTwoCutLoopMeasure b v (l + r) τ σ).map (tag ∘ loopSampleRelabelSecondCut b τ) = _
      rw [← Measure.map_map hTag (loopSampleRelabelSecondCut b τ).measurable, map_fixedTwoCutLoopMeasure]
    let _ : IsFiniteMeasure (fixedPermutationLoopMeasure b v (l + r) (τ.symm * σ)) :=
      ⟨by rw [fixedPermutationLoopMeasure_univ b v (add_pos hl hr)]; exact ENNReal.ofReal_lt_top⟩
    rw [hMap]
    exact Integrable.of_bound (hf.comp (measurable_fst.prodMk measurable_snd.fst.snd)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p ↦ hM (p.1, p.2.1.2))
  have hBranch (τ σ : Perm) :
      (∫ p : Lift, f (τ.symm * σ, relabelConfiguration b τ p.1.1.2)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) = ∫ p, C p ∂W τ σ := by
    let g (z : Cfg) := f (τ.symm * σ, relabelConfiguration b τ z)
    have hg : Measurable g := hf.comp (measurable_const.prodMk (relabelConfiguration b τ).measurable)
    have hC : Measurable C := hf.comp (measurable_fst.prodMk measurable_snd.fst.snd)
    change (∫ p : Lift, g p.1.1.2 ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) = _
    rw [← integral_map measurable_fst.fst.snd.aemeasurable hg.aestronglyMeasurable,
      map_canonicalSubperiodLiftedBranchMeasure_markConfiguration b v hl hr τ σ,
      integral_map measurable_fst.snd.aemeasurable hg.aestronglyMeasurable]
    unfold W
    exact (integral_map (measurable_const.prodMk (loopSampleRelabelSecondCut b τ).measurable).aemeasurable
      hC.aestronglyMeasurable).symm
  change _ = ∫ p, C p ∂canonicalLoopMeasure b v T
  rw [hEq, integral_smul_measure, integral_smul_measure, integral_smul_measure]
  simp only [smul_eq_mul]
  rw [integral_finsetSum_measure (fun τ _ ↦ integrable_finsetSum_measure.mpr fun σ _ ↦ hInt τ σ)]
  have hInner (τ : Perm) : (∫ p, C p ∂∑ σ : Perm, W τ σ) = ∑ σ : Perm, ∫ p, C p ∂W τ σ :=
    integral_finsetSum_measure (fun σ _ ↦ hInt τ σ)
  simp only [hInner, canonicalSubperiodBranchAverage, hBranch, canonicalSubperiodLiftedNormalization,
    Nf, Z, pow_two, ENNReal.toReal_mul, mul_assoc]

variable (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap

private def shortMarks (A : Set (Torus b.side)) (p : Lift) : Finset Label :=
  canonicalSubperiodShortTerminalMarks b (D) A p

/-- The local marks discarded by the sufficient short-trajectory screen. -/
def canonicalSubperiodDiameterLoss (A : Set (Torus b.side)) (p : Lift) : ℕ :=
  (localCellLabels A p.1.1.2 \ shortMarks b r radius regularity clearance anchorCap visitorCap A p).card

/-- The local short-trajectory marks actually frozen by the protocol. -/
def canonicalSubperiodShortFreezeLoss (baseline : Record) (A : Set (Torus b.side)) (p : Lift) : ℕ :=
  (shortMarks b r radius regularity clearance anchorCap visitorCap A p ∩
    ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p).card

private theorem measurableSet_mem_shortMarks {A : Set (Torus b.side)} (hA : MeasurableSet A) (j : Label) :
    MeasurableSet {p : Lift | j ∈ shortMarks b r radius regularity clearance anchorCap visitorCap A p} := by
  simp only [shortMarks, canonicalSubperiodShortTerminalMarks, Finset.mem_filter, mem_localCellLabels, ofPred_and]
  exact (((measurable_pi_apply j).comp measurable_fst.fst.snd) hA).inter
    ((D).measurableSet_shortArmPair j |>.preimage (measurable_canonicalSubperiodFreezeSample b))

private theorem measurableSet_not_mem_closedTerminal (baseline : Record) (j : Label) :
    MeasurableSet {p : Lift | j ∉ ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p} := by
  have h := ((D).dynamicGeometry baseline).observedTests Prod.fst measurable_fst
    (Prod.snd ∘ canonicalSubperiodFreezeSample b) (measurable_canonicalSubperiodFreezeSample b).snd
  exact (h.measurableSet_mem_frozenAt Finset.univ Finset.univ.card j).compl

private theorem measurable_canonicalSubperiodSurvivingCount_univ (baseline : Record)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    Measurable (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap
      baseline Finset.univ A) := by
  apply measurable_openArmFinsetCount
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofPred_and]
  exact (((measurable_pi_apply j).comp measurable_fst.fst.snd) hA).inter
    (measurableSet_not_mem_closedTerminal b r radius regularity clearance anchorCap visitorCap baseline j)

private theorem measurable_canonicalSubperiodDiameterLoss {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    Measurable (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A) := by
  apply measurable_openArmFinsetCount
  intro j
  simp only [Finset.mem_sdiff, mem_localCellLabels, ofPred_and]
  exact (((measurable_pi_apply j).comp measurable_fst.fst.snd) hA).inter
    ((measurableSet_mem_shortMarks b r radius regularity clearance anchorCap visitorCap hA j).compl)

private theorem measurable_canonicalSubperiodShortFreezeLoss (baseline : Record)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    Measurable (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A) := by
  apply measurable_openArmFinsetCount
  intro j
  simp only [Finset.mem_inter, ofPred_and]
  apply (measurableSet_mem_shortMarks b r radius regularity clearance anchorCap visitorCap hA j).inter
  have h := (measurableSet_not_mem_closedTerminal b r radius regularity clearance anchorCap visitorCap baseline j).compl
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, mem_compl_iff, not_not]

private theorem localNumber_le_surviving_add_losses (baseline : Record) (A : Set (Torus b.side)) (p : Lift) :
    localNumber A p.1.1.2 ≤
      canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline Finset.univ A p +
      canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A p +
      canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A p := by
  let C := localCellLabels A p.1.1.2
  let B := shortMarks b r radius regularity clearance anchorCap visitorCap A p
  let F := ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p
  have hB : B ⊆ C := Finset.filter_subset _ _
  have hCount₁ : (C \ B).card + B.card = C.card := by
    simpa only [Finset.inter_eq_left.mpr hB, Finset.inter_comm] using Finset.card_sdiff_add_card_inter C B
  have hCount₂ := Finset.card_sdiff_add_card_inter B F
  have hLe : (B \ F).card ≤ canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap
      baseline Finset.univ A p := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjB, hjF⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_localCellLabels A p.1.1.2 j).mp (hB hjB), hjF⟩
  change C.card ≤ _ + (C \ B).card + (B ∩ F).card
  omega

/-- The survivor mass on the diagonal per unit of physical region volume. -/
def canonicalSubperiodSurvivingDiagonalDensity (l : ℝ) (hr : 0 < r) (baseline : Record) (fill : Arm)
    (A : Set (Torus b.side)) : ℝ :=
  (canonicalSubperiodLiftedNormalization b v T * ∑ τ : Perm, ∑ σ : Perm, ∑ root : Label,
    ∫⁻ x in A, canonicalSubperiodSurvivingSplitDiagonalMass b r radius regularity clearance anchorCap visitorCap
      v l hr root τ σ baseline Finset.univ fill x ∂volume).toReal / (volume : Measure (Torus b.side)).real A

theorem canonicalSubperiodSurvivingDiagonalDensity_eq_integral {l : ℝ} (hl : 0 < l) (hr : 0 < r)
    (baseline : Record) (fill : Arm) (A : Set (Torus b.side)) (hA : MeasurableSet A) :
    canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance anchorCap visitorCap l hr baseline fill A =
      ∫ p : Lift, (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap
        baseline Finset.univ A p : ℝ) / (volume : Measure (Torus b.side)).real A ∂canonicalSubperiodLiftedMeasure b v T l hr := by
  unfold canonicalSubperiodSurvivingDiagonalDensity
  rw [← lintegral_canonicalSubperiodSurvivingCount_eq_diagonal b r radius regularity clearance anchorCap visitorCap
    v T hl hr baseline fill A hA, integral_div]
  let f := canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline Finset.univ A
  have hf := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    (measurable_canonicalSubperiodSurvivingCount_univ b r radius regularity clearance anchorCap visitorCap baseline hA)
  have h := integral_toReal (μ := canonicalSubperiodLiftedMeasure b v T l hr) hf.aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ENNReal.natCast_lt_top (n := f p))
  simpa only [Function.comp_apply, ENNReal.toReal_natCast] using (congrArg
    (fun a : ℝ ↦ a / (volume : Measure (Torus b.side)).real A) h.symm)

private def phaseZeroCount (A : Set (Torus b.side)) (C : Label → Set Perm) (w : Perm × Cfg) : ℕ :=
  ((localCellLabels A w.2).filter fun j ↦ w.1 ∈ C j).card

private theorem measurable_phaseZeroCount {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (C : Label → Set Perm) : Measurable (phaseZeroCount b A C) := by
  apply measurable_openArmFinsetCount
  intro j
  simp only [Finset.mem_filter, mem_localCellLabels, ofPred_and]
  exact (((measurable_pi_apply j).comp measurable_snd) hA).inter
    (measurable_fst (MeasurableSet.of_discrete (s := C j)))

private theorem phaseZeroCount_eq (A : Set (Torus b.side)) (C : Label → Set Perm) (p : CanonicalLoopSample b) :
    (phaseZeroCount b A C (p.1, p.2.1.2) : ℝ) = canonicalTerminalCount b A C p := by
  unfold phaseZeroCount canonicalTerminalCount localCellLabels
  rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [canonicalPhaseZeroPosition, indicator, mem_inter_iff, mem_preimage, Pi.one_apply]
  split <;> simp_all

private theorem localNumber_relabelConfiguration (A : Set (Torus b.side)) (τ : Perm) (z : Cfg) :
    localNumber A (relabelConfiguration b τ z) = localNumber A z := by
  unfold localNumber localCellLabels
  rw [Finset.card_filter, Finset.card_filter]
  simp only [relabelConfiguration_apply]
  exact Equiv.sum_comp τ fun j ↦ if z j ∈ A then 1 else 0

private theorem phaseZeroCount_relabel_le (A : Set (Torus b.side)) (C : Label → Set Perm) (τ σ : Perm) (z : Cfg) :
    phaseZeroCount b A C (τ.symm * σ, relabelConfiguration b τ z) ≤ localNumber A z := by
  rw [← localNumber_relabelConfiguration b A τ z]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A canonical cycle-selected population supplies a lower bound on
surviving diagonal density after paying the actual lifted diameter and
short-arm freezing losses. The region can be any measurable set. -/
theorem canonicalTerminalCount_lower_survivingDiagonalDensity {l : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hElapsed : l + r = T.val⁻¹ / 2) (baseline : Record) (fill : Arm)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    (C : Label → Set Perm) :
    let V := (volume : Measure (Torus b.side)).real A
    (∫ p, canonicalTerminalCount b A C p / V ∂canonicalLoopMeasure b v T) -
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        ((canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A p : ℕ) : ℝ) / V) -
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        ((canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A p : ℕ) : ℝ) / V) ≤
    canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance anchorCap visitorCap l hr baseline fill A := by
  intro V
  let s := canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline Finset.univ A
  let d := canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A
  let q := canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A
  let density (n : ℕ) := (n : ℝ) / V
  let f (w : Perm × Cfg) := density (phaseZeroCount b A C w)
  let S := density ∘ s
  let H := density ∘ d
  let F := density ∘ q
  have hDensity (n : ℕ) (hn : n ≤ b.particles) : ‖density n‖ ≤ (b.particles : ℝ) / V := by
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) hVol.le
  have hTest (w : Perm × Cfg) : ‖f w‖ ≤ (b.particles : ℝ) / V :=
    hDensity _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles))
  have hf : Measurable f := (measurable_of_countable density).comp (measurable_phaseZeroCount b hA C)
  have hS (τ σ : Perm) : Integrable S (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) :=
    integral_bounded_on_liftedBranch b v hl hr τ σ ((measurable_of_countable density).comp
      (measurable_canonicalSubperiodSurvivingCount_univ b r radius regularity clearance anchorCap visitorCap baseline hA))
      (fun p ↦ hDensity (s p) ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles)))
  have hH (τ σ : Perm) : Integrable H (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) :=
    integral_bounded_on_liftedBranch b v hl hr τ σ ((measurable_of_countable density).comp
      (measurable_canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap hA))
      (fun p ↦ hDensity (d p) ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles)))
  have hF (τ σ : Perm) : Integrable F (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) :=
    integral_bounded_on_liftedBranch b v hl hr τ σ ((measurable_of_countable density).comp
      (measurable_canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline hA))
      (fun p ↦ hDensity (q p) ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles)))
  have hLaw := canonicalSubperiodBranchAverage_markConfiguration b v T hl hr hElapsed f hf _ hTest
  have hMean : (∫ p, canonicalTerminalCount b A C p / V ∂canonicalLoopMeasure b v T) =
      canonicalSubperiodBranchAverage b v T l hr
        (fun τ σ p ↦ f (τ.symm * σ, relabelConfiguration b τ p.1.1.2)) := by
    rw [hLaw]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p ↦
      congrArg (fun x : ℝ ↦ x / V) (phaseZeroCount_eq b A C p).symm
  have hBound (τ σ : Perm) :
      (∫ p : Lift, f (τ.symm * σ, relabelConfiguration b τ p.1.1.2)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) ≤
        (∫ p, S p ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) +
        (∫ p, H p ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) +
        ∫ p, F p ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ := by
    have hAdd := integral_add ((hS τ σ).add (hH τ σ)) (hF τ σ)
    simp only [Pi.add_apply] at hAdd
    rw [← integral_add (hS τ σ) (hH τ σ), ← hAdd]
    refine integral_mono (integral_bounded_on_liftedBranch b v hl hr τ σ
      (hf.comp (measurable_const.prodMk ((relabelConfiguration b τ).measurable.comp measurable_fst.fst.snd)))
      (fun p ↦ hTest (τ.symm * σ, relabelConfiguration b τ p.1.1.2)))
      (((hS τ σ).add (hH τ σ)).add (hF τ σ)) fun p ↦ ?_
    have hp := (phaseZeroCount_relabel_le b A C τ σ p.1.1.2).trans
      (localNumber_le_surviving_add_losses b r radius regularity clearance anchorCap visitorCap baseline A p)
    simpa only [density, Nat.cast_add, add_div, S, H, F, Function.comp_apply, f, s, d, q, Pi.add_apply] using
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp : (_ : ℝ) ≤ _) hVol.le)
  have hSum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset Perm)) fun τ _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset Perm)) fun σ _ ↦ hBound τ σ)
    (ENNReal.toReal_nonneg (a := canonicalSubperiodLiftedNormalization b v T))
  simp only [Finset.sum_add_distrib, mul_add] at hSum
  rw [canonicalSubperiodSurvivingDiagonalDensity_eq_integral b v T r radius regularity clearance anchorCap visitorCap
    hl hr baseline fill A hA]
  change _ - canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ H) -
    canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ F) ≤ ∫ p, S p ∂canonicalSubperiodLiftedMeasure b v T l hr
  rw [← canonicalSubperiodBranchAverage_eq_integral b v T hr S hS, hMean]
  unfold canonicalSubperiodBranchAverage
  linarith only [hSum]

set_option maxHeartbeats 800000 in
/-- The mean short-arm freezing loss is bounded by the actual probability
of a failed site test and the canonical local population error. -/
theorem canonicalSubperiodShortFreezeLoss_branchAverage_le {l : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hElapsed : l + r = T.val⁻¹ / 2) (hRadius : 0 < radius) (hClearance : clearance ≤ radius)
    (baseline : Record) (z : Torus b.side) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hLocal : ∀ x ∈ A, torusDistance b.side z x ≤ radius) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    (ρ : ℝ) :
    let V := (volume : Measure (Torus b.side)).real A
    canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
      (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A p : ℝ) / V) ≤
      ρ * (canonicalSubperiodLiftedMeasure b v T l hr).real
        {p | ¬ (D).SitePass (canonicalSubperiodFreezeSample b p) z} +
        ∫ p, |canonicalTerminalCount b A (fun _ ↦ univ) p / V - ρ| ∂canonicalLoopMeasure b v T := by
  intro V
  let B : Set Lift := {p | ¬ (D).SitePass (canonicalSubperiodFreezeSample b p) z}
  let W := canonicalSubperiodLiftedBranchMeasure b v l hr
  let N := canonicalSubperiodLiftedNormalization b v T
  let loss (p : Lift) := (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A p : ℝ) / V
  let err (p : Lift) := |(localNumber A p.1.1.2 : ℝ) / V - ρ|
  have hBranch (τ σ : Perm) : (∫ p, loss p ∂W τ σ) ≤ ρ * (W τ σ).real B + ∫ p, err p ∂W τ σ := by
    let _ := canonicalSubperiodLiftedBranchMeasure_isFinite b v hl hr τ σ
    exact integral_canonicalSubperiodFrozenLoss_le b hr τ σ hRadius hClearance anchorCap visitorCap baseline
      (subperiodOuterRecordLaw b l) (W τ σ) (withDensity_absolutelyContinuous _ _) z hA hLocal hVol ρ
  have hB : MeasurableSet B := ((D).measurableSet_sitePass z).compl.preimage (measurable_canonicalSubperiodFreezeSample b)
  let f : Lift → ℝ := B.indicator 1
  have hf (τ σ : Perm) : Integrable f (W τ σ) := by
    let _ := canonicalSubperiodLiftedBranchMeasure_isFinite b v hl hr τ σ
    exact (integrable_const (1 : ℝ)).indicator hB
  have hBad := canonicalSubperiodBranchAverage_eq_integral b v T hr f hf
  simp only [canonicalSubperiodBranchAverage, f, integral_indicator_one hB] at hBad
  let g (w : Perm × Cfg) := |(localNumber A w.2 : ℝ) / V - ρ|
  have hg : Measurable g := (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    ((measurable_localNumber hA).comp measurable_snd)).div_const V |>.sub_const ρ).abs
  have hgBound (w : Perm × Cfg) : ‖g w‖ ≤ (b.particles : ℝ) / V + |ρ| := by
    have hw : localNumber A w.2 ≤ b.particles :=
      (localNumber_le_card A w.2).trans_eq (Fintype.card_fin b.particles)
    change ‖|(localNumber A w.2 : ℝ) / V - ρ|‖ ≤ _
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc
      _ ≤ |(localNumber A w.2 : ℝ) / V| + |ρ| := abs_sub _ _
      _ ≤ _ := add_le_add (by
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hw) hVol.le) le_rfl
  have hErr := canonicalSubperiodBranchAverage_markConfiguration b v T hl hr hElapsed g hg _ hgBound
  have hTestEq (τ σ : Perm) (p : Lift) : g (τ.symm * σ, relabelConfiguration b τ p.1.1.2) = err p := by
    simp [g, err, localNumber_relabelConfiguration]
  have hCanonical (p : CanonicalLoopSample b) : g (p.1, p.2.1.2) =
      |canonicalTerminalCount b A (fun _ ↦ univ) p / V - ρ| := by
    change |(localNumber A p.2.1.2 : ℝ) / V - ρ| = _
    have hCount : (localNumber A p.2.1.2 : ℝ) = canonicalTerminalCount b A (fun _ ↦ univ) p := by
      simpa only [phaseZeroCount, mem_univ, Finset.filter_true, localNumber] using
        phaseZeroCount_eq b A (fun _ ↦ univ) p
    rw [hCount]
  simp only [hTestEq, hCanonical, canonicalSubperiodBranchAverage] at hErr
  have hSum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset Perm)) fun τ _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset Perm)) fun σ _ ↦ hBranch τ σ)
    (ENNReal.toReal_nonneg (a := N))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hSum
  change N.toReal * (∑ τ : Perm, ∑ σ : Perm, ∫ p, loss p ∂W τ σ) ≤
    ρ * (canonicalSubperiodLiftedMeasure b v T l hr).real B +
      ∫ p, |canonicalTerminalCount b A (fun _ ↦ univ) p / V - ρ| ∂canonicalLoopMeasure b v T
  rw [← hErr, ← hBad]
  simpa only [N, W, mul_left_comm, mul_assoc] using hSum

private theorem canonicalTerminalEligibleCounts_integrable (hZ : 0 < interactionPartitionFunction b v T)
    (α : Icc (0 : ℝ) 1) {A : Set (Torus b.side)} (hA : MeasurableSet A) (P periods : ℕ) :
    Integrable (canonicalTerminalEligibleCount b A P periods) (canonicalMarkedLoopMeasure b v T α) ∧
      Integrable (fun p : CanonicalMarkedLoopSample b ↦ terminalMarkedCount (canonicalTerminalLongLabels b A P p.1) p.2)
        (canonicalMarkedLoopMeasure b v T α) := by
  let μ := canonicalLoopMeasure b v T
  let η := markLaw (ι := Label) α
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  let ν := μ.prod η
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod η))
  let E := canonicalTerminalEligibleCount b A P periods
  let M (p : CanonicalMarkedLoopSample b) := terminalMarkedCount (canonicalTerminalLongLabels b A P p.1) p.2
  have hM (p : CanonicalMarkedLoopSample b) : M p ≤ (b.particles : ℝ) := by
    unfold M terminalMarkedCount
    calc
      _ ≤ ∑ _j ∈ canonicalTerminalLongLabels b A P p.1, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        unfold terminalMarkIndicator
        split <;> norm_num
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_univ (canonicalTerminalLongLabels b A P p.1)).trans_eq
          (Fintype.card_fin b.particles)
  have hE (p : CanonicalMarkedLoopSample b) : 0 ≤ E p := by
    apply Finset.sum_nonneg
    intro j _
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hEM := canonicalTerminalEligibleCount_le_marked b A P periods
  change Integrable E ν ∧ Integrable M ν
  exact ⟨Integrable.of_bound (measurable_canonicalTerminalEligibleCount b hA P periods).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hE p)]
        exact (hEM p).trans (hM p)),
    Integrable.of_bound (measurable_canonicalTerminalMarkedCount b hA P).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg ((hE p).trans (hEM p))]
        exact hM p)⟩

/-- The marked eligible source density is a lower bound for the mean
unmarked long-cycle density. Averaging all marks before the eligibility
screen cancels the marking probability in the normalization. -/
theorem integral_canonicalTerminalEligibleDensity_le_long (hZ : 0 < interactionPartitionFunction b v T)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hVol : 0 < (volume : Measure (Torus b.side)).real A) (P periods : ℕ) :
    let V := (volume : Measure (Torus b.side)).real A
    (∫ p, canonicalTerminalEligibleCount b A P periods p / ((α : ℝ) * V) ∂canonicalMarkedLoopMeasure b v T α) ≤
      ∫ p, (canonicalTerminalLongLabels b A P p).card / V ∂canonicalLoopMeasure b v T := by
  intro V
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let M (p : CanonicalMarkedLoopSample b) := terminalMarkedCount (canonicalTerminalLongLabels b A P p.1) p.2
  obtain ⟨hE, hM⟩ := canonicalTerminalEligibleCounts_integrable b v T hZ α hA P periods
  calc
    _ ≤ ∫ p, M p / ((α : ℝ) * V) ∂canonicalMarkedLoopMeasure b v T α :=
      integral_mono (hE.div_const _) (hM.div_const _) fun p ↦
        div_le_div_of_nonneg_right (canonicalTerminalEligibleCount_le_marked b A P periods p) (mul_pos hα hVol).le
    _ = _ := integral_terminalMarkedDiameterCount_eq (μ := μ) α hα (canonicalTerminalLongLabels b A P) hVol hM

/-- The existing marked eligible count error transfers directly to the
all-eligible physical split diagonal. The loss terms are the actual
canonical lifted trajectory loss and the actual frozen-short loss. -/
theorem canonicalSubperiodSurvivingDiagonalDensity_lower_of_eligibleSupply {l : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hElapsed : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T) (baseline : Record) (fill : Arm)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (P periods : ℕ) (density supplyError : ℝ)
    (hSupply : (∫ p, |canonicalTerminalEligibleCount b A P periods p /
      ((α : ℝ) * (volume : Measure (Torus b.side)).real A) - density| ∂canonicalMarkedLoopMeasure b v T α) ≤ supplyError) :
    let V := (volume : Measure (Torus b.side)).real A
    density - supplyError - canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A p : ℝ) / V) -
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A p : ℝ) / V) ≤
    canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance anchorCap visitorCap l hr baseline fill A := by
  intro V
  let μ := canonicalLoopMeasure b v T
  let η := markLaw (ι := Label) α
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  let ν := μ.prod η
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod η))
  let E (p : CanonicalMarkedLoopSample b) := canonicalTerminalEligibleCount b A P periods p / ((α : ℝ) * V)
  have hE : Integrable E ν := ((canonicalTerminalEligibleCounts_integrable b v T hZ α hA P periods).1).div_const _
  have hDiff := abs_integral_le_integral_abs (μ := ν) (f := fun p ↦ E p - density)
  rw [integral_sub hE (integrable_const _), integral_const, probReal_univ, one_smul] at hDiff
  have hEligible : density - supplyError ≤ ∫ p, E p ∂ν := by
    have hAbs := (neg_abs_le ((∫ p, E p ∂ν) - density)).trans_eq rfl
    change (∫ p, |E p - density| ∂ν) ≤ supplyError at hSupply
    linarith only [hDiff, hAbs, hSupply]
  have hLower := canonicalTerminalCount_lower_survivingDiagonalDensity b v T r radius regularity clearance
    anchorCap visitorCap hl hr hElapsed baseline fill hA hVol (fun j ↦ {σ | P < rootedCycleLength σ j})
  simp_rw [← canonicalTerminalLongLabels_card_eq b A P] at hLower
  have hMean := integral_canonicalTerminalEligibleDensity_le_long b v T hZ α hα hA hVol P periods
  change (∫ p, E p ∂ν) ≤ ∫ p, ((canonicalTerminalLongLabels b A P p).card : ℝ) / V ∂μ at hMean
  linarith only [hEligible, hLower, hMean]

/-- The cycle-activity supply theorem gives a finite lower bound for the
normalized surviving diagonal on any measurable positive-volume region. -/
theorem canonicalSubperiodSurvivingDiagonalDensity_lower_of_cycleActivities {l : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hElapsed : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T) (baseline : Record) (fill : Arm)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    {P Q periods : ℕ} (hPQ : P ≤ Q) (hPeriods : periods ≤ Q) (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ))
    (a q : ℕ → ℝ) {thermal : ℝ} (hThermal : 0 ≤ thermal)
    (ha : ∀ n < min b.particles P, 0 ≤ a n) (hq : ∀ n < min b.particles P, 0 ≤ q n)
    (hBath : ∀ n < min b.particles P,
      0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (hAccept : ∀ n < min b.particles P, ENNReal.ofReal (q n) ≤
      cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n))
    (hRatio : ∀ n < min b.particles P, ∀ m < min b.particles P,
      m + 1 ≤ b.particles - (n + 1) →
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m) :
    let V := (volume : Measure (Torus b.side)).real A
    let ρ := (b.particles : ℝ) / b.volume
    let total := canonicalTerminalCount b A (fun _ ↦ univ)
    let upper := ∑ n ∈ Finset.range (min b.particles P), canonicalTerminalCycleActivity b v T n
    let lower := canonicalTerminalShortLowerActivity b v T P q
    let pair := canonicalTerminalShortPairActivity b T P a
    let band := ∑ n ∈ terminalCycleBand b P Q, canonicalTerminalCycleActivity b v T n
    let supplyError := (∫ p, |total p / V - ρ| ∂canonicalLoopMeasure b v T) +
      Real.sqrt (pair ^ 2 + ((P : ℝ) / V) * upper - 2 * thermal * lower + thermal ^ 2) +
      band + Real.sqrt (ρ / ((α : ℝ) * V)) + 2 * (periods : ℝ) * (α : ℝ) * ρ
    ρ - thermal - supplyError - canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap A p : ℝ) / V) -
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline A p : ℝ) / V) ≤
        canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance anchorCap visitorCap l hr baseline fill A := by
  intro V ρ total upper lower pair band supplyError
  exact canonicalSubperiodSurvivingDiagonalDensity_lower_of_eligibleSupply b v T r radius regularity clearance
    anchorCap visitorCap hl hr hElapsed hZ baseline fill hA hVol α hα Q periods (ρ - thermal) supplyError
    (integral_abs_canonicalTerminalEligibleDensity_sub_le_of_cycleActivities b v T hZ hA hVol hPQ hPeriods
      α hα a q hThermal ha hq hBath hAccept hRatio)

end
end BoseEinstein
