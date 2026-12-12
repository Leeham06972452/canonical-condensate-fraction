import BoseEinstein.OpenArmSubperiodDiagonalFreezing

/-! # Finite-volume diagonal mass of the surviving roots -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext Set
open scoped Classical ENNReal

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box)

local notation "Label" => Fin b.particles
local notation "Arm" => SubperiodSplitArm b
local notation "Record" => OpenArmPhysicalFreezeRecord Label (Label × Fin 2) b.side
local notation "Perm" => Equiv.Perm Label

variable (armTime radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "D" => canonicalSubperiodFreezeData b armTime radius regularity clearance anchorCap visitorCap

local instance (root : Label) (S : Finset Label) :
    MeasurableSpace (FreezeOutcome (SubperiodSplitRecord b root) Arm S) :=
  @Sigma.instMeasurableSpace S.powerset
    (fun F ↦ (SubperiodSplitRecord b root × (FrozenArm F.val → Arm)) × (RemainingArm F.val → Arm))
    (fun _ ↦ inferInstance)

/-- The diagonal split mass, retaining only terminal slices in which the
distinguished root survives. Each slice includes its full interaction weight. -/
def canonicalSubperiodSurvivingSplitDiagonalMass (v : Interaction) (l : ℝ) (hTime : 0 < armTime)
    (root : Label) (τ σ : Perm) (baseline : Record) (S : Finset Label) (fill : Arm) (x : Torus b.side) : ℝ≥0∞ :=
  let E := subperiodSplitFreezeData b root x x armTime radius regularity clearance anchorCap visitorCap
  ∑ F : S.powerset, if root ∉ F.val then
    subperiodSplitSliceLaw b v l hTime root τ σ x x (E.dynamicGeometry baseline) S F.val fill univ
    else 0

/-- The sum of the observed survivor slices is the original split measure
of the event that the distinguished label stays unfrozen. -/
theorem canonicalSubperiodSurvivingSplitDiagonalMass_eq_measure (v : Interaction) {l : ℝ} (hl : 0 < l)
    (hTime : 0 < armTime) (root : Label) (τ σ : Perm) (baseline : Record) (S : Finset Label)
    (fill : Arm) (x : Torus b.side) :
    let E := subperiodSplitFreezeData b root x x armTime radius regularity clearance anchorCap visitorCap
    canonicalSubperiodSurvivingSplitDiagonalMass b armTime radius regularity clearance anchorCap visitorCap
        v l hTime root τ σ baseline S fill x =
      subperiodSplitLiftedLaw b v l hTime root τ σ x x
        {p | root ∉ (E.dynamicGeometry baseline).terminalSet S E.markPosition p} := by
  intro E
  let G := E.dynamicGeometry baseline
  let H : Set (FreezeOutcome (SubperiodSplitRecord b root) Arm S) := {o | root ∉ o.1.val}
  have hH : MeasurableSet H := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro F
    change MeasurableSet ((tagFreezeOutcome (Ω := SubperiodSplitRecord b root) (A := Arm) S F) ⁻¹' H)
    by_cases h : root ∈ F.val <;> simp [H, tagFreezeOutcome, h]
  have hObs := G.measurable_observe S E.markPosition E.measurable_markPositions fill
  have hLaw := map_subperiodSplitLiftedLaw_observe b v hl hTime root τ σ x x radius regularity clearance
    anchorCap visitorCap baseline S fill
  change (subperiodSplitLiftedLaw b v l hTime root τ σ x x).map (G.observe S E.markPosition) = _ at hLaw
  change _ = subperiodSplitLiftedLaw b v l hTime root τ σ x x ((G.observe S E.markPosition) ⁻¹' H)
  rw [← Measure.map_apply hObs hH, hLaw, Measure.finsetSum_apply]
  unfold canonicalSubperiodSurvivingSplitDiagonalMass
  apply Finset.sum_congr rfl
  intro F _
  have hTag : Measurable (tagFreezeOutcome (Ω := SubperiodSplitRecord b root) (A := Arm) S F) :=
    Measurable.of_le_map (iInf_le _ F)
  rw [Measure.map_apply hTag hH]
  by_cases h : root ∈ F.val <;> simp [H, tagFreezeOutcome, h]

/-- A closed lifted root and its diagonal split root either both survive
or both freeze, even though the protocols may differ after a root freezes. -/
theorem canonicalSubperiodLiftedDiagonalSurvives_iff (baseline : Record) (root : Label)
    (p : CanonicalSubperiodArmArray b) (S : Finset Label) :
    let q := liftedSubperiodDiagonalCoordinates b root p
    let E := subperiodSplitFreezeData b root q.1 q.1 armTime radius regularity clearance anchorCap visitorCap
    root ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p ↔
      root ∉ (E.dynamicGeometry baseline).terminalSet S E.markPosition q.2 := by
  intro q E
  constructor
  · intro h
    have hF := (canonicalSubperiodLiftedDiagonalTerminalSet_eq_iff b root armTime radius regularity clearance
      anchorCap visitorCap baseline p S h).mp rfl
    exact hF.symm ▸ h
  · intro h
    have hF := (canonicalSubperiodLiftedDiagonalTerminalSet_eq_iff b root armTime radius regularity clearance
      anchorCap visitorCap baseline p S h).mpr rfl
    exact hF.symm ▸ h

private theorem measurableSet_canonicalSubperiodLiftedSurvives (baseline : Record) (root : Label)
    (S : Finset Label) :
    MeasurableSet {p : CanonicalSubperiodArmArray b |
      root ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p} := by
  let G := (D).dynamicGeometry baseline
  let d (p : CanonicalSubperiodArmArray b) : Record := fun j s ↦ (p.2 (j, s), p.1.1.2 j)
  have hd : Measurable d := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun s ↦
    (((measurable_pi_apply (j, s)).comp measurable_snd).prodMk
      ((measurable_pi_apply j).comp measurable_fst.fst.snd))
  exact ((G.observedTests Prod.fst measurable_fst d hd).measurableSet_mem_frozenAt S S.card root).compl

/-- Integrating one surviving root over a measurable region gives the
closed weighted two-cut measure of its survival and position event. -/
theorem lintegral_canonicalSubperiodSurvivingSplitDiagonalMass_eq_measure (v : Interaction) {l : ℝ}
    (hl : 0 < l) (hTime : 0 < armTime) (root : Label) (τ σ : Perm) (baseline : Record) (S : Finset Label)
    (fill : Arm) (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) :
    (∫⁻ x in Q, canonicalSubperiodSurvivingSplitDiagonalMass b armTime radius regularity clearance anchorCap
      visitorCap v l hTime root τ σ baseline S fill x ∂volume) =
      canonicalSubperiodLiftedBranchMeasure b v l hTime τ σ
        {p | p.1.1.2 root ∈ Q ∧ root ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p} := by
  let μ := canonicalSubperiodLiftedBranchMeasure b v l hTime τ σ
  let G := (D).dynamicGeometry baseline
  let A : Set (CanonicalSubperiodArmArray b) :=
    {p | p.1.1.2 root ∈ Q ∧ root ∉ G.terminalSet S (D).markPosition p}
  have hA : MeasurableSet A := (
    ((measurable_pi_apply root).comp measurable_fst.fst.snd) hQ).inter
    (measurableSet_canonicalSubperiodLiftedSurvives b armTime radius regularity clearance anchorCap visitorCap
      baseline root S)
  let reassemble (q : Torus b.side × (SubperiodSplitRecord b root × ((Label × Fin 2) → Arm))) :
      CanonicalSubperiodArmArray b := (subperiodDiagonalClosedRecord b root q.1 q.2.1, q.2.2)
  have hReassemble : Measurable reassemble :=
    ((((subperiodDiagonalEndpointEquiv b root).symm.measurable.comp
      (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd)
  let test := (reassemble ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hTest : Measurable test := measurable_const.indicator (hA.preimage hReassemble)
  have hLeft (p : CanonicalSubperiodArmArray b) : test (liftedSubperiodDiagonalCoordinates b root p) =
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
    have hp : reassemble (liftedSubperiodDiagonalCoordinates b root p) = p :=
      Prod.ext (subperiodDiagonalClosedRecord_liftedCoordinates b root p) rfl
    simp [test, preimage, indicator, hp]
  change _ = μ A
  rw [← lintegral_indicator_one (μ := μ) hA]
  change _ = ∫⁻ p, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ
  rw [← lintegral_congr (μ := μ) hLeft]
  rw [lintegral_canonicalSubperiodLiftedBranchMeasure_diagonal b v hl hTime root τ σ hTest,
    ← lintegral_indicator hQ]
  apply lintegral_congr
  intro x
  let E := subperiodSplitFreezeData b root x x armTime radius regularity clearance anchorCap visitorCap
  let U : Set (SubperiodSplitRecord b root × ((Label × Fin 2) → Arm)) :=
    {p | root ∉ (E.dynamicGeometry baseline).terminalSet S E.markPosition p}
  let ν := subperiodSplitLiftedLaw b v l hTime root τ σ x x
  have hQRecord (z : SubperiodSplitRecord b root) :
      (subperiodDiagonalClosedRecord b root x z).1.2 root = x := by
    change ((splitRootConfiguration b root) ((splitRootConfiguration b root).symm (x, z.1.2))).1 = x
    rw [MeasurableEquiv.apply_symm_apply]
  have hCoord (p : SubperiodSplitRecord b root × ((Label × Fin 2) → Arm)) :
      reassemble (x, p) ∈ A ↔ x ∈ Q ∧ p ∈ U := by
    change ((subperiodDiagonalClosedRecord b root x p.1).1.2 root ∈ Q ∧
      root ∉ G.terminalSet S (D).markPosition (subperiodDiagonalClosedRecord b root x p.1, p.2)) ↔
      x ∈ Q ∧ root ∉ (E.dynamicGeometry baseline).terminalSet S E.markPosition p
    rw [hQRecord]
    apply and_congr_right
    intro _
    constructor
    · intro h
      have hF := (canonicalSubperiodDiagonalTerminalSet_eq_iff b root x armTime radius regularity clearance
        anchorCap visitorCap baseline p.1 p.2 S h).mp rfl
      exact hF.symm ▸ h
    · intro h
      have hF := (canonicalSubperiodDiagonalTerminalSet_eq_iff b root x armTime radius regularity clearance
        anchorCap visitorCap baseline p.1 p.2 S h).mpr rfl
      exact hF.symm ▸ h
  by_cases hx : x ∈ Q
  · have hSet : U = {p | reassemble (x, p) ∈ A} := by
      ext p
      exact ((hCoord p).trans (and_iff_right hx)).symm
    have hU : MeasurableSet U := by
      rw [hSet]
      exact (hReassemble.comp measurable_prodMk_left) hA
    rw [indicator_of_mem hx, canonicalSubperiodSurvivingSplitDiagonalMass_eq_measure b armTime radius regularity
      clearance anchorCap visitorCap v hl hTime root τ σ baseline S fill x]
    change ν U = ∫⁻ p, test (x, p) ∂ν
    rw [← lintegral_indicator_one hU]
    apply lintegral_congr
    intro p
    simp [test, indicator, hCoord p, hx]
  · rw [indicator_of_notMem hx]
    symm
    calc
      _ = ∫⁻ _ : SubperiodSplitRecord b root × ((Label × Fin 2) → Arm), 0 ∂ν :=
        lintegral_congr fun p ↦ by simp [test, hCoord p, hx]
      _ = _ := lintegral_zero

/-- The normalization has one factorial for each independent cut,
and the interaction partition function for the closed probability law. -/
def canonicalSubperiodLiftedNormalization (v : Interaction) (T : Temperature) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)) ^ 2

/-- The closed two-cut measure with all physical arm lifts retained,
after taking the same canonical mixture over both cut permutations. -/
def canonicalSubperiodLiftedMeasure (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ}
    (hr : 0 < r) : Measure (CanonicalSubperiodArmArray b) :=
  canonicalSubperiodLiftedNormalization b v T •
    ∑ τ : Perm, ∑ σ : Perm, canonicalSubperiodLiftedBranchMeasure b v l hr τ σ

/-- The actual closed mixture has the same total mass as the canonical
loop measure when both lengths sum to the physical half-period. -/
theorem canonicalSubperiodLiftedMeasure_univ (v : Interaction) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hElapsed : l + r = T.val⁻¹ / 2) :
    canonicalSubperiodLiftedMeasure b v T l hr univ = canonicalLoopMeasure b v T univ := by
  let Nf := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let Z := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹
  have hLift (τ σ : Perm) : canonicalSubperiodLiftedBranchMeasure b v l hr τ σ univ =
      fixedTwoCutLoopMeasure b v (l + r) τ σ univ := by
    have h := congrArg (fun μ : Measure (Configuration b) ↦ μ univ)
      (map_canonicalSubperiodLiftedBranchMeasure_markConfiguration b v hl hr τ σ)
    simpa only [Measure.map_apply (measurable_fst.fst.snd : Measurable
        (fun p : CanonicalSubperiodArmArray b ↦ p.1.1.2)) MeasurableSet.univ,
      Measure.map_apply (measurable_fst.snd : Measurable (fun p : LoopPathSample b ↦ p.1.2))
        MeasurableSet.univ, preimage_univ] using h
  have hCanonical : canonicalLoopMeasure b v T = Z • Nf • Nf •
      ∑ τ : Perm, ∑ σ : Perm, (fixedTwoCutLoopMeasure b v (l + r) τ σ).map
        (fun p ↦ (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) := by
    rw [hElapsed]
    exact canonicalLoopMeasure_eq_twoCutSum b v T
  have hLoop (τ σ : Perm) : ((fixedTwoCutLoopMeasure b v (l + r) τ σ).map
        (fun p ↦ (τ.symm * σ, loopSampleRelabelSecondCut b τ p))) univ =
      fixedTwoCutLoopMeasure b v (l + r) τ σ univ := by
    rw [Measure.map_apply (measurable_const.prodMk (loopSampleRelabelSecondCut b τ).measurable)
      MeasurableSet.univ, preimage_univ]
  have hTotal := congrArg (fun μ : Measure (CanonicalLoopSample b) ↦ μ univ) hCanonical
  change canonicalLoopMeasure b v T univ = _ at hTotal
  rw [canonicalSubperiodLiftedMeasure]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply] at hTotal ⊢
  simp only [hLoop] at hTotal
  simp only [hLift]
  simpa only [canonicalSubperiodLiftedNormalization, Nf, Z, pow_two, mul_assoc] using hTotal.symm

theorem isProbabilityMeasure_canonicalSubperiodLiftedMeasure (v : Interaction) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) : IsProbabilityMeasure (canonicalSubperiodLiftedMeasure b v T l hr) := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  exact ⟨(canonicalSubperiodLiftedMeasure_univ b v T hl hr hElapsed).trans measure_univ⟩

/-- Count the surviving eligible marks whose phase-zero positions lie in `Q`. -/
def canonicalSubperiodSurvivingCount (baseline : Record) (S : Finset Label) (Q : Set (Torus b.side))
    (p : CanonicalSubperiodArmArray b) : ℕ :=
  (S.filter fun j ↦ p.1.1.2 j ∈ Q ∧
    j ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p).card

theorem lintegral_canonicalSubperiodSurvivingCount_eq_sum (baseline : Record) (S : Finset Label)
    (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) (μ : Measure (CanonicalSubperiodArmArray b)) :
    (∫⁻ p, (canonicalSubperiodSurvivingCount b armTime radius regularity clearance anchorCap visitorCap baseline S Q p : ℝ≥0∞)
      ∂μ) = ∑ j ∈ S, μ {p | p.1.1.2 j ∈ Q ∧ j ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p} := by
  let E (j : Label) : Set (CanonicalSubperiodArmArray b) :=
    {p | p.1.1.2 j ∈ Q ∧ j ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p}
  have hE (j : Label) : MeasurableSet (E j) :=
    (((measurable_pi_apply j).comp measurable_fst.fst.snd) hQ).inter
      (measurableSet_canonicalSubperiodLiftedSurvives b armTime radius regularity clearance anchorCap visitorCap
        baseline j S)
  let f (j : Label) := (E j).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf (j : Label) : Measurable (f j) := measurable_const.indicator (hE j)
  have hCount (p : CanonicalSubperiodArmArray b) :
      (canonicalSubperiodSurvivingCount b armTime radius regularity clearance anchorCap visitorCap baseline S Q p : ℝ≥0∞) =
        ∑ j ∈ S, f j p := by
    unfold canonicalSubperiodSurvivingCount
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p ∈ E j
    · have hp := h
      change p.1.1.2 j ∈ Q ∧ j ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p at hp
      simp [hp, f, indicator_of_mem h]
    · have hp := h
      change ¬ (p.1.1.2 j ∈ Q ∧ j ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p) at hp
      simp [hp, f, indicator_of_notMem h]
  rw [lintegral_congr hCount, lintegral_finsetSum S (fun j _ ↦ hf j)]
  exact Finset.sum_congr rfl fun j _ ↦ lintegral_indicator_one (hE j)

/-- With all marks initially eligible, the normalized sum of the physical
split survivor diagonals integrated over `Q` is the expected number of
unfrozen marks in `Q` under the closed canonical lifted law. -/
theorem lintegral_canonicalSubperiodSurvivingCount_eq_diagonal (v : Interaction) (T : Temperature)
    {l : ℝ} (hl : 0 < l) (hTime : 0 < armTime) (baseline : Record) (fill : Arm)
    (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) :
    (∫⁻ p, (canonicalSubperiodSurvivingCount b armTime radius regularity clearance anchorCap visitorCap
        baseline Finset.univ Q p : ℝ≥0∞)
      ∂canonicalSubperiodLiftedMeasure b v T l hTime) =
      canonicalSubperiodLiftedNormalization b v T * ∑ τ : Perm, ∑ σ : Perm, ∑ root : Label,
        ∫⁻ x in Q, canonicalSubperiodSurvivingSplitDiagonalMass b armTime radius regularity clearance anchorCap
          visitorCap v l hTime root τ σ baseline Finset.univ fill x ∂volume := by
  rw [canonicalSubperiodLiftedMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  apply congrArg (fun z : ℝ≥0∞ ↦ canonicalSubperiodLiftedNormalization b v T * z)
  apply Finset.sum_congr rfl
  intro τ _
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro σ _
  rw [lintegral_canonicalSubperiodSurvivingCount_eq_sum b armTime radius regularity clearance anchorCap visitorCap
    baseline Finset.univ Q hQ]
  exact Finset.sum_congr rfl fun root _ ↦
    (lintegral_canonicalSubperiodSurvivingSplitDiagonalMass_eq_measure b armTime radius regularity clearance anchorCap
      visitorCap v hl hTime root τ σ baseline Finset.univ fill Q hQ).symm

end
end BoseEinstein
