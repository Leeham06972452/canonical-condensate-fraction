import BoseEinstein.CanonicalSubperiodPathSelectionLaw
import BoseEinstein.CanonicalSubperiodPairCellEnvironment
import BoseEinstein.CanonicalSubperiodTerminalGlobalPairMeasure

/-! # The native terminal cell exterior is a marginal of the path coupling -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private recordedFibreEquiv recordedFibreEquiv_val from BoseEinstein.CanonicalSubperiodTerminalGlobalPairMeasure

noncomputable section

variable (b : Box)

abbrev CanonicalSubperiodPairedSample :=
  Σ j : CanonicalSubperiodPairStratum b, CanonicalSubperiodPairFibre b j

abbrev CanonicalSubperiodTerminalCellSample (m : ℕ) :=
  Σ k : Σ j, CanonicalSubperiodPairCellCode b j m, CanonicalSubperiodPairCellFibre b k.1 k.2

local notation "Selected" => (Σ j : CanonicalSubperiodSelectedStratum b, CanonicalSubperiodSelectedFibre b j)
local notation "Paired" => CanonicalSubperiodPairedSample b
local notation "Cells" m => CanonicalSubperiodTerminalCellSample b m
local notation "Perm" => Equiv.Perm (Fin b.particles)
local notation "rep[" D "," k "]" => canonicalRecordedAnchorRepresentative D k

/-- Forget the free names by reading a free mark at its actual incoming
anchor and retaining its outgoing partner. -/
def canonicalSubperiodSelectedPairs (z : Selected) : Paired :=
  let j := z.1
  let D := subperiodSplitRecordedMarkSet b j.2.1.val j.2.2
  let τ := (recordedFibreEquiv D).symm j.1.1
  let σ := (recordedFibreEquiv D).symm j.1.2
  let π := (canonicalFreeAssignmentPairNames D (rep[D, τ.1]) (rep[D, σ.1]) (τ.2, σ.2)).1
  ⟨⟨j.2, τ.1, σ.1, π⟩, canonicalSubperiodPairedPositionReadout b j.2.1.val (rep[D, τ.1]) j.2.2 τ.2 z.2⟩

theorem measurable_canonicalSubperiodSelectedPairs : Measurable (canonicalSubperiodSelectedPairs b) := by
  apply measurable_deletionSigmaFamily
  intro j
  let D := subperiodSplitRecordedMarkSet b j.2.1.val j.2.2
  let τ := (recordedFibreEquiv D).symm j.1.1
  let σ := (recordedFibreEquiv D).symm j.1.2
  let π := (canonicalFreeAssignmentPairNames D (rep[D, τ.1]) (rep[D, σ.1]) (τ.2, σ.2)).1
  let k : CanonicalSubperiodPairStratum b := ⟨j.2, τ.1, σ.1, π⟩
  exact (measurableEmbedding_deletionSigmaMk (E := CanonicalSubperiodPairFibre b) k).measurable.comp
    (measurable_canonicalSubperiodPairedPositionReadout b j.2.1.val (rep[D, τ.1]) j.2.2 τ.2)

private theorem sum_pairing_names (D : Finset (Fin b.particles))
    {M : Type*} [AddCommMonoid M] (f : Perm → Perm → M) :
    (∑ τ : Perm, ∑ σ : Perm, f τ σ) =
      ∑ k : CanonicalRecordedAnchors D, ∑ k' : CanonicalRecordedAnchors D,
        let τ := rep[D, k]
        let σ := rep[D, k']
        let L := CanonicalAvailableAnchors D τ
        let R := CanonicalAvailableAnchors D σ
        ∑ π : L ≃ R, ∑ n : CanonicalFreeMarks D ≃ L,
          let ac := (canonicalFreeAssignmentPairNames D τ σ).symm (π, n)
          f ac.1.val ac.2.val := by
  let E := recordedFibreEquiv D
  have hKeys : (∑ τ : Perm, ∑ σ : Perm, f τ σ) =
      ∑ k : CanonicalRecordedAnchors D, ∑ a : CanonicalAssignmentFibre D (rep[D, k]),
        ∑ k' : CanonicalRecordedAnchors D, ∑ c : CanonicalAssignmentFibre D (rep[D, k']), f a.val c.val := by
    rw [← E.sum_comp (fun τ ↦ ∑ σ : Perm, f τ σ), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [recordedFibreEquiv_val, ← E.sum_comp (f a.val), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun c _ ↦
      congrArg (f a.val) (recordedFibreEquiv_val D k' c)
  rw [hKeys]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k' _
  let τ := rep[D, k]
  let σ := rep[D, k']
  let e := canonicalFreeAssignmentPairNames D τ σ
  calc
    _ = ∑ ac : CanonicalAssignmentFibre D τ × CanonicalAssignmentFibre D σ, f ac.1.val ac.2.val :=
      (Fintype.sum_prod_type' _).symm
    _ = ∑ pn : (CanonicalAvailableAnchors D τ ≃ CanonicalAvailableAnchors D σ) ×
        (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ), f (e.symm pn).1.val (e.symm pn).2.val :=
      (e.symm.sum_comp (fun ac ↦ f ac.1.val ac.2.val)).symm
    _ = _ := Fintype.sum_prod_type _

variable (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "ν[" q "]" => canonicalSubperiodSelectedLaw b v T l hr radius regularity clearance
  anchorCap visitorCap baseline fill q
local notation "fibre[" q "]" => canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q
local notation "sFibre[" q "]" => canonicalSubperiodSelectedFibreMeasure b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q
local notation "mass" => canonicalSubperiodPairFibreWeight b v T
local notation "N" => canonicalSubperiodLiftedNormalization b v T

/-- The normalized physical pair coordinates before restricting to a
terminal cell and dropping its compact positions. -/
def canonicalSubperiodPairedLaw (q : ℝ) : Measure Paired :=
  deletionSigmaEnvironment mass fibre[q]

set_option maxHeartbeats 1600000 in
private theorem selectedPairs_fixedSelection_reindex (hl : 0 < l) (q : ℝ)
    (h : CanonicalSubperiodSelection b) :
    let D := subperiodSplitRecordedMarkSet b h.1.val h.2
    (∑ τ : Perm, ∑ σ : Perm,
      (sFibre[q] ((τ, σ), h)).map (canonicalSubperiodSelectedPairs b ∘ Sigma.mk ((τ, σ), h))) =
      ∑ k : CanonicalRecordedAnchors D, ∑ k' : CanonicalRecordedAnchors D,
        ∑ π : CanonicalAvailableAnchors D (rep[D, k]) ≃ CanonicalAvailableAnchors D (rep[D, k']),
          let j : CanonicalSubperiodPairStratum b := ⟨h, k, k', π⟩
          (Fintype.card (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D (rep[D, k])) : ℝ≥0∞) •
            (fibre[q] j).map (Sigma.mk j) := by
  intro D
  let f (τ σ : Perm) := (sFibre[q] ((τ, σ), h)).map (canonicalSubperiodSelectedPairs b ∘ Sigma.mk ((τ, σ), h))
  change (∑ τ : Perm, ∑ σ : Perm, f τ σ) = _
  rw [sum_pairing_names b D f]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  let τ := rep[D, k]
  let σ := rep[D, k']
  let j : CanonicalSubperiodPairStratum b := ⟨h, k, k', π⟩
  let e := canonicalFreeAssignmentPairNames D τ σ
  let n₀ := canonicalFreeAssignmentAnchorNames D τ (Subtype.mk τ (fun _ _ ↦ rfl))
  let ac₀ := e.symm (π, n₀)
  have hTerm (n : CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) :
      f (e.symm (π, n)).1.val (e.symm (π, n)).2.val = (fibre[q] j).map (Sigma.mk j) := by
    let ac := e.symm (π, n)
    let j' : CanonicalSubperiodSelectedStratum b := ((ac.1.val, ac.2.val), h)
    let R := canonicalSubperiodPairedPositionReadout b h.1.val τ h.2 ac.1
    have hτ : (recordedFibreEquiv D).symm ac.1.val = ⟨k, ac.1⟩ :=
      (recordedFibreEquiv D).symm_apply_eq.mpr (recordedFibreEquiv_val D k ac.1).symm
    have hσ : (recordedFibreEquiv D).symm ac.2.val = ⟨k', ac.2⟩ :=
      (recordedFibreEquiv D).symm_apply_eq.mpr (recordedFibreEquiv_val D k' ac.2).symm
    have hπ : e ac = (π, n) := e.apply_symm_apply _
    have hread : canonicalSubperiodSelectedPairs b ∘ Sigma.mk j' = Sigma.mk j ∘ R := by
      funext p
      change (let a := (recordedFibreEquiv D).symm ac.1.val
              let c := (recordedFibreEquiv D).symm ac.2.val
              let π' := (canonicalFreeAssignmentPairNames D (rep[D, a.1]) (rep[D, c.1]) (a.2, c.2)).1
              (⟨⟨h, a.1, c.1, π'⟩, canonicalSubperiodPairedPositionReadout b h.1.val (rep[D, a.1]) h.2 a.2 p⟩ : Paired)) =
        ⟨j, R p⟩
      rw [hτ, hσ]
      dsimp only
      change (⟨⟨h, k, k', (e ac).1⟩, R p⟩ : Paired) = ⟨j, R p⟩
      rw [hπ]
    have hEqπ : (e ac).1 = (e ac₀).1 := by rw [hπ, e.apply_symm_apply]
    have hMap := map_canonicalSubperiodClosedSelectionSummand_eq_of_fixedPairing b h.1.val τ σ h.2
      v l hr radius regularity clearance anchorCap visitorCap baseline fill hl q ac.1 ac₀.1 ac.2 ac₀.2 hEqπ
    change (sFibre[q] j').map R = fibre[q] j at hMap
    change (sFibre[q] j').map (canonicalSubperiodSelectedPairs b ∘ Sigma.mk j') = _
    rw [hread, ← Measure.map_map (measurableEmbedding_deletionSigmaMk j).measurable
      (measurable_canonicalSubperiodPairedPositionReadout b h.1.val τ h.2 ac.1), hMap]
  change (∑ n : CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ,
    f (e.symm (π, n)).1.val (e.symm (π, n)).2.val) = _
  simp_rw [hTerm]
  rw [Finset.sum_const, Finset.card_univ]
  ext S _
  simp [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul, j, τ]

set_option maxHeartbeats 1400000 in
/-- The physical pair law is the exact pushforward, with the original
name multiplicities included by its stratum weights. -/
theorem measurePreserving_canonicalSubperiodSelectedPairs (hl : 0 < l) (q : ℝ) :
    MeasurePreserving (canonicalSubperiodSelectedPairs b) ν[q]
      (canonicalSubperiodPairedLaw b v T l hr radius regularity clearance anchorCap visitorCap
        baseline fill q) := by
  have hm := measurable_canonicalSubperiodSelectedPairs b
  refine ⟨hm, ?_⟩
  unfold canonicalSubperiodSelectedLaw canonicalSubperiodPairedLaw deletionSigmaEnvironment
  rw [Measure.map_finset_sum' hm.aemeasurable]
  have h (j : CanonicalSubperiodSelectedStratum b) :
      (N • ((sFibre[q] j).map (Sigma.mk j))).map (canonicalSubperiodSelectedPairs b) =
        N • (sFibre[q] j).map (canonicalSubperiodSelectedPairs b ∘ Sigma.mk j) := by
    rw [Measure.map_smul N hm.aemeasurable, Measure.map_map hm (measurableEmbedding_deletionSigmaMk j).measurable]
  simp_rw [h, ← Finset.smul_sum]
  have hWeight (j : CanonicalSubperiodPairStratum b) :
      mass j • (fibre[q] j).map (Sigma.mk j) =
        N • (Fintype.card (CanonicalFreeMarks (subperiodSplitRecordedMarkSet b j.1.1.val j.1.2) ≃
          CanonicalSubperiodPairAnchor b j) : ℝ≥0∞) • (fibre[q] j).map (Sigma.mk j) := by
    rw [smul_smul]
    rfl
  simp_rw [hWeight]
  rw [← Finset.smul_sum]
  congr 1
  let a (j : CanonicalSubperiodSelectedStratum b) :=
    (sFibre[q] j).map (canonicalSubperiodSelectedPairs b ∘ Sigma.mk j)
  change (∑ j, a j) = _
  rw [Fintype.sum_prod_type a, Finset.sum_comm,
    Fintype.sum_sigma (fun j : CanonicalSubperiodPairStratum b ↦
      (Fintype.card (CanonicalFreeMarks (subperiodSplitRecordedMarkSet b j.1.1.val j.1.2) ≃
        CanonicalSubperiodPairAnchor b j) : ℝ≥0∞) • (fibre[q] j).map (Sigma.mk j))]
  apply Finset.sum_congr rfl
  intro h' _
  rw [Fintype.sum_prod_type (fun p : Perm × Perm ↦ a (p, h'))]
  simp only [Fintype.sum_sigma]
  exact selectedPairs_fixedSelection_reindex b v l hr radius regularity clearance anchorCap visitorCap baseline
    fill hl q h'


/-- Read the actual compact set and cell locations of the remaining
coordinates, then discard the compact positions. -/
def canonicalSubperiodPairedCells {m : ℕ} (hm : 0 < m) (p : Paired) : Cells m :=
  let c := canonicalSubperiodPairCellCode b p.1 hm p.2
  ⟨⟨p.1, c⟩, canonicalSubperiodPairCellRead b p.1 c p.2⟩

private theorem pairedCells_preimage {m : ℕ} (hm : 0 < m)
    (j : CanonicalSubperiodPairStratum b) (S : Set (Cells m)) :
    (canonicalSubperiodPairedCells b hm ∘ Sigma.mk j) ⁻¹' S =
      ⋃ c : CanonicalSubperiodPairCellCode b j m,
        {p | canonicalSubperiodPairCellCode b j hm p = c} ∩
          (Sigma.mk ⟨j, c⟩ ∘ canonicalSubperiodPairCellRead b j c) ⁻¹' S := by
  ext p
  simp only [mem_preimage, Function.comp_apply, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hp
    exact ⟨canonicalSubperiodPairCellCode b j hm p, rfl, hp⟩
  · rintro ⟨c, hc, hp⟩
    subst c
    exact hp

theorem measurable_canonicalSubperiodPairedCells {m : ℕ} (hm : 0 < m) :
    Measurable (canonicalSubperiodPairedCells b hm) := by
  apply measurable_deletionSigmaFamily
  intro j S hS
  change MeasurableSet ((canonicalSubperiodPairedCells b hm ∘ Sigma.mk j) ⁻¹' S)
  rw [pairedCells_preimage]
  exact MeasurableSet.iUnion fun c ↦
    (measurableSet_canonicalSubperiodPairCellCode_eq b j hm c).inter
      (((measurableEmbedding_deletionSigmaMk (E := fun k : Σ j, CanonicalSubperiodPairCellCode b j m ↦
        CanonicalSubperiodPairCellFibre b k.1 k.2) ⟨j, c⟩).measurable.comp
        (measurable_canonicalSubperiodPairCellRead b j c)) hS)

local notation "pairLaw[" q "]" => canonicalSubperiodPairedLaw b v T l hr radius regularity clearance
  anchorCap visitorCap baseline fill q
local notation "cells[" q "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill T q hm

set_option maxHeartbeats 1200000 in
/-- The measured readout is exactly the existing terminal cell environment,
including the restriction to each cell code. -/
theorem measurePreserving_canonicalSubperiodPairedCells (q : ℝ) {m : ℕ} (hm : 0 < m) :
    MeasurePreserving (canonicalSubperiodPairedCells b hm) pairLaw[q] cells[q,hm] := by
  have hf := measurable_canonicalSubperiodPairedCells b hm
  refine ⟨hf, ?_⟩
  ext S hS
  rw [Measure.map_apply hf hS]
  unfold canonicalSubperiodPairedLaw canonicalSubperiodTerminalCellEnvironment
    canonicalSubperiodPairMeasuredEnvironment deletionSigmaEnvironment
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  let g (k : Σ j, CanonicalSubperiodPairCellCode b j m) : ℝ≥0∞ := by
    let _ : ∀ c : CanonicalSubperiodPairCellCode b k.1 m,
        MeasurableSpace (CanonicalSubperiodPairCellFibre b k.1 c) := fun _ ↦ inferInstance
    exact mass k.1 * ((deletionRefinedFibreMeasure (E := fun c ↦ CanonicalSubperiodPairCellFibre b k.1 c)
      (fibre[q] k.1) (canonicalSubperiodPairCellCode b k.1 hm)
      (fun c ↦ canonicalSubperiodPairCellRead b k.1 c) k.2).map (Sigma.mk k)) S
  change _ = ∑ k, g k
  rw [Fintype.sum_sigma g]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_apply (measurableEmbedding_deletionSigmaMk (E := CanonicalSubperiodPairFibre b) j).measurable
    (hf hS)]
  change mass j * (fibre[q] j) ((canonicalSubperiodPairedCells b hm ∘ Sigma.mk j) ⁻¹' S) = _
  rw [pairedCells_preimage]
  let C := CanonicalSubperiodPairCellCode b j m
  let tag (c : C) : CanonicalSubperiodPairFibre b j → Cells m :=
    Sigma.mk ⟨j, c⟩ ∘ canonicalSubperiodPairCellRead b j c
  let A (c : C) := {p | canonicalSubperiodPairCellCode b j hm p = c}
  let F (c : C) := A c ∩ tag c ⁻¹' S
  have hTag (c : C) : Measurable (tag c) :=
    (measurableEmbedding_deletionSigmaMk (E := fun k : Σ j, CanonicalSubperiodPairCellCode b j m ↦
      CanonicalSubperiodPairCellFibre b k.1 k.2) ⟨j, c⟩).measurable.comp (measurable_canonicalSubperiodPairCellRead b j c)
  have hA (c : C) : MeasurableSet (A c) := measurableSet_canonicalSubperiodPairCellCode_eq b j hm c
  have hF (c : C) : MeasurableSet (F c) := (hA c).inter (hTag c hS)
  have hDisjoint : Pairwise (fun c d ↦ Disjoint (F c) (F d)) := by
    intro c d hne
    exact disjoint_left.mpr fun _ hp hq ↦ hne (hp.1.symm.trans hq.1)
  change mass j * (fibre[q] j) (⋃ c, F c) = _
  rw [measure_iUnion hDisjoint hF, tsum_fintype, Finset.mul_sum]
  simp only [g]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  let key : Σ j, CanonicalSubperiodPairCellCode b j m := ⟨j, c⟩
  let e : CanonicalSubperiodPairCellFibre b j c → Cells m :=
    @Sigma.mk _ (fun k : Σ j, CanonicalSubperiodPairCellCode b j m ↦ CanonicalSubperiodPairCellFibre b k.1 k.2) key
  have he : Measurable e := (measurableEmbedding_deletionSigmaMk
    (E := fun k : Σ j, CanonicalSubperiodPairCellCode b j m ↦ CanonicalSubperiodPairCellFibre b k.1 k.2)
    key).measurable
  change (fibre[q] j) (F c) =
    (((fibre[q] j).restrict (A c)).map (canonicalSubperiodPairCellRead b j c)).map e S
  rw [Measure.map_map he (measurable_canonicalSubperiodPairCellRead b j c), Measure.map_apply (hTag c) hS,
    Measure.restrict_apply (hTag c hS), inter_comm]

/-- Read the native terminal cell exterior on the joint full-path sample. -/
def canonicalSubperiodPathSelectionCells {m : ℕ} (hm : 0 < m) :
    CanonicalSubperiodPathSelectionSample b → Cells m :=
  canonicalSubperiodPairedCells b hm ∘ canonicalSubperiodSelectedPairs b ∘ canonicalSubperiodPathSelectionSelected b

theorem measurePreserving_canonicalSubperiodPathSelectionCells (hl : 0 < l) (q : ℝ)
    {m : ℕ} (hm : 0 < m) (P : Measure (CanonicalSubperiodPathSelectionSample b))
    (hSelected : MeasurePreserving (canonicalSubperiodPathSelectionSelected b) P ν[q]) :
    MeasurePreserving (canonicalSubperiodPathSelectionCells b hm) P cells[q,hm] :=
  (measurePreserving_canonicalSubperiodPairedCells b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill q hm).comp
      ((measurePreserving_canonicalSubperiodSelectedPairs b v T l hr radius regularity clearance
        anchorCap visitorCap baseline fill hl q).comp hSelected)

end
end BoseEinstein
