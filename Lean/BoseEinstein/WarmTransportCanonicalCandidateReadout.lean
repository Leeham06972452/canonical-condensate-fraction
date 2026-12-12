import BoseEinstein.WarmTransportCandidateMassLower
import BoseEinstein.WarmTransportSiteFailureReadout
import BoseEinstein.CanonicalWholePeriodCenteredRemoval
import BoseEinstein.SparseFieldTorusSmoothingMesh

/-! Canonical site and diameter tests read through the original two-cut coordinates. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal
open private warmTransportCanonicalStitchCandidateMass from BoseEinstein.WarmTransportTerminalMassSelectionPenalty
open private measurable_canonicalPhaseZeroPosition from BoseEinstein.CanonicalTerminalCountMean

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "P" => Equiv.Perm (Fin b.particles)
local notation "I" => Fin b.particles
local notation "M" => I → Bool
local notation "Z" => LabelledEndpoints b × WholePeriodPathArray b
local notation "d" => wholePeriodCanonicalHalfTime T
local notation "stitch" => wholePeriodCanonicalStitch b T k
local notation "read" => fixedTwoCutChronologicalPaths b d

private def canonicalTwoCutRelabel (a c : P) (p : LoopPathSample b) : CanonicalLoopSample b :=
  (a.symm * c, loopSampleRelabelSecondCut b a p)

local notation "rel" => canonicalTwoCutRelabel b

private theorem fixedTwoCutChronologicalPaths_snd_relabel (a c : P) (p : LoopPathSample b) :
    (read a c p).2 = (read 1 (a.symm * c) (loopSampleRelabelSecondCut b a p)).2 := by
  have hBranch (t : ℝ) : fixedTwoCutBranchPaths b t a c p =
      fixedTwoCutBranchPaths b t 1 (a.symm * c) (loopSampleRelabelSecondCut b a p) := by
    unfold fixedTwoCutBranchPaths
    rw [show (1 : P).symm * (a.symm * c) = a.symm * c by
      rw [show (1 : P).symm = 1 from rfl, one_mul]]
    have hId (x : Configuration b) : relabelConfiguration b (1 : P) x = x := by
      ext i
      simp
    have he : loopSampleRelabelSecondCut b 1 (loopSampleRelabelSecondCut b a p) =
        loopSampleRelabelSecondCut b a p := by
      change ((p.1.1, relabelConfiguration b (1 : P) (relabelConfiguration b a p.1.2)), p.2) = _
      rw [hId]
      rfl
    rw [he]
  simp only [fixedTwoCutChronologicalPaths, fixedTwoCutChainArrays, hBranch]

/-- The four physical site tests are a function of the original canonical loop record. -/
def WarmTransportCanonicalLoopSitePass (r reg clearance : ℝ) (cap visitors : ℕ)
    (x : Torus b.side) (p : CanonicalLoopSample b) : Prop :=
  (stitch 1 1 (fun _ ↦ false)).WarmTransportCanonicalSitePass r reg clearance cap visitors
    (read 1 p.1 p.2) x

theorem measurableSet_warmTransportCanonicalLoopSitePass (r reg clearance : ℝ) (cap visitors : ℕ)
    (x : Torus b.side) :
    MeasurableSet {p | WarmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x p} := by
  have hRead : Measurable (fun p : CanonicalLoopSample b ↦ read 1 p.1 p.2) :=
    measurable_from_prod_countable_right fun σ ↦ measurable_fixedTwoCutChronologicalPaths b d 1 σ
  exact hRead ((stitch 1 1 (fun _ ↦ false)).measurableSet_warmTransportCanonicalSitePass
    r reg clearance cap visitors x)

/-- Site pass is preserved by absorption of the first two-cut permutation. -/
theorem warmTransportCanonicalLoopSitePass_relabel (r reg clearance : ℝ) (cap visitors : ℕ)
    (x : Torus b.side) (a c : P) (m : M) (p : LoopPathSample b) :
    (stitch a c m).WarmTransportCanonicalSitePass r reg clearance cap visitors (read a c p) x ↔
      WarmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x (rel a c p) := by
  have hPath := fixedTwoCutChronologicalPaths_snd_relabel b T a c p
  have hPos (q : Bool × I) :
      wholePeriodVertexPosition b a (read a c p).1 q =
        wholePeriodVertexPosition b 1 (read 1 (a.symm * c) (loopSampleRelabelSecondCut b a p)).1 q := by
    rcases q with ⟨j, i⟩
    cases j
    · rfl
    · change relabelConfiguration b a p.1.2 i =
        relabelConfiguration b (1 : P) (relabelConfiguration b a p.1.2) i
      simp
  unfold WarmTransportCanonicalLoopSitePass OpenArmWholePeriodStitch.WarmTransportCanonicalSitePass
  change _ ↔ _
  simp only [wholePeriodCanonicalStitch, canonicalTwoCutRelabel]
  simp_rw [hPos, hPath]
  rfl

private theorem canonicalLoopHalfPath_eq_occupationBranch (p : CanonicalLoopSample b) (c : Bool) :
    canonicalLoopHalfPath b T c p = if c then secondOccupationBranch b (d).val p.1 p.2
      else firstOccupationBranch b (d).val p.2 := by
  cases c <;> rfl

/-- A canonical short window passes precisely the chronological distance test
used by the actual lifted freeze measure. -/
theorem not_canonicalWholePeriodDiameterFail_relabel (a c : P) (p : LoopPathSample b)
    (i : I) (R : ℝ) :
    ¬ canonicalWholePeriodDiameterFail b T k R i (rel a c p) ↔
      ∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
        torusDistance b.side ((read a c p).2 (wholePeriodPieceSlot (a.symm * c) k i j.val) q 0)
          ((read a c p).2 (wholePeriodPieceSlot (a.symm * c) k i l.val) u 0) ≤ R := by
  have hPiece (n : Fin (2 * halfPieces k)) (q : Time) :
      canonicalWholePeriodChronologicalPiece b T k i (rel a c p) n q =
        (read a c p).2 (wholePeriodPieceSlot (a.symm * c) k i n.val) q 0 := by
    rw [fixedTwoCutChronologicalPaths_snd_relabel]
    let slot := wholePeriodPieceSlot (a.symm * c) k i n.val
    change canonicalLoopHalfPath b T (!slot.1) (rel a c p) (if slot.1 then reverseTime q else q) slot.2 = _
    rw [canonicalLoopHalfPath_eq_occupationBranch]
    change (if !slot.1 then secondOccupationBranch b (d).val (a.symm * c) (loopSampleRelabelSecondCut b a p)
      else firstOccupationBranch b (d).val (loopSampleRelabelSecondCut b a p))
      (if slot.1 then reverseTime q else q) slot.2 = _
    rw [show (1 : P) = Equiv.refl I from rfl, fixedTwoCutChronologicalPaths_refl_slot]
    cases slot.1 <;> rfl
  rw [canonicalWholePeriodDiameterFail_iff_chronological]
  simp_rw [hPiece, not_exists, not_lt]

private def warmTransportFixedCutTerminalWindow
    (a c : P) (r reg clearance : ℝ) (cap visitors : ℕ) (x : Torus b.side)
    (U : Set (Torus b.side)) (R : ℝ) (i : I) : Set Z :=
  {z | z.1.2 (a i) ∈ U ∧
    (stitch a c (fun _ ↦ false)).WarmTransportCanonicalSitePass r reg clearance cap visitors z x ∧
      ∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
        torusDistance b.side (z.2 (wholePeriodPieceSlot (a.symm * c) k i j.val) q 0)
          (z.2 (wholePeriodPieceSlot (a.symm * c) k i l.val) u 0) ≤ R}

private theorem measurableSet_warmTransportFixedCutTerminalWindow
    (a c : P) (r reg clearance : ℝ) (cap visitors : ℕ) (x : Torus b.side)
    (U : Set (Torus b.side)) (hU : MeasurableSet U) (R : ℝ) (i : I) :
    MeasurableSet (warmTransportFixedCutTerminalWindow b T k a c r reg clearance cap visitors x U R i) := by
  have hPos : Measurable (fun z : Z ↦ z.1.2 (a i)) :=
    (measurable_pi_apply (a i)).comp measurable_fst.snd
  let E := Fin (2 * halfPieces k) → ConfigurationPath 1 b.side
  let f (z : Z) : E := fun j ↦ z.2 (wholePeriodPieceSlot (a.symm * c) k i j.val)
  have hf : Measurable f := measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp measurable_snd
  let α : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  let W := wholePeriodMarkPieceWeight b.side k univ R α
  have hW : Measurable W := measurable_wholePeriodMarkPieceWeight b.side k MeasurableSet.univ R α
  have hEq (γ : E) : W γ = 0 ↔ ∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
      torusDistance b.side (γ j q 0) (γ l u 0) ≤ R := by
    by_cases h : ∃ (j l : Fin (2 * halfPieces k)) (q u : Time), R < torusDistance b.side (γ j q 0) (γ l u 0)
    · obtain ⟨j, l, q, u, hlt⟩ := h
      have hMem : γ ∈ {p : E | p (wholePeriodSegmentCenterPiece k) 0 0 ∈ (univ : Set (Torus b.side)) ∧
          ∃ (j l : Fin (2 * halfPieces k)) (q u : Time), R < torusDistance b.side (p j q 0) (p l u 0)} :=
        ⟨mem_univ _, ⟨j, l, q, u, hlt⟩⟩
      have hOne : W γ = 1 := by
        unfold W wholePeriodMarkPieceWeight
        rw [indicator_of_mem hMem]
        rfl
      exact iff_of_false (by simp [hOne]) (fun hp ↦ hlt.not_ge (hp j l q u))
    · have hNotMem : γ ∉ {p : E | p (wholePeriodSegmentCenterPiece k) 0 0 ∈ (univ : Set (Torus b.side)) ∧
          ∃ (j l : Fin (2 * halfPieces k)) (q u : Time), R < torusDistance b.side (p j q 0) (p l u 0)} :=
        fun hp ↦ h hp.2
      have hZero : W γ = 0 := by
        unfold W wholePeriodMarkPieceWeight
        exact indicator_of_notMem hNotMem _
      exact iff_of_true hZero (fun j l q u ↦ le_of_not_gt (fun hlt ↦ h ⟨j, l, q, u, hlt⟩))
  have hShort : MeasurableSet {z : Z | ∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
      torusDistance b.side (f z j q 0) (f z l u 0) ≤ R} := by
    have hSet : {z : Z | ∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
        torusDistance b.side (f z j q 0) (f z l u 0) ≤ R} = (W ∘ f) ⁻¹' {0} := by
      ext z
      exact (hEq (f z)).symm
    rw [hSet]
    exact (hW.comp hf) (measurableSet_singleton 0)
  exact (hPos hU).inter
    (((stitch a c (fun _ ↦ false)).measurableSet_warmTransportCanonicalSitePass r reg clearance cap visitors x).inter hShort)
/-- An original canonical label lies in the cube, passes the local site tests, and has
a short chronological window. -/
def warmTransportCanonicalTerminalEvent (r reg clearance : ℝ) (cap visitors : ℕ)
    (x : Torus b.side) (U : Set (Torus b.side)) (R : ℝ) (i : I) : Set (CanonicalLoopSample b) :=
  {p | canonicalPhaseZeroPosition b i p ∈ U ∧
    WarmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x p ∧
      ¬canonicalWholePeriodDiameterFail b T k R i p}

theorem measurableSet_warmTransportCanonicalTerminalEvent
    (r reg clearance : ℝ) (cap visitors : ℕ) (x : Torus b.side)
    (U : Set (Torus b.side)) (hU : MeasurableSet U) (R : ℝ) (i : I) :
    MeasurableSet (warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i) :=
  ((measurable_canonicalPhaseZeroPosition b i) hU).inter
    ((measurableSet_warmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x).inter
      (measurableSet_canonicalWholePeriodDiameterFail b T k R i).compl)

private theorem preimage_warmTransportCanonicalTerminalEvent_relabel
    (a c : P) (r reg clearance : ℝ) (cap visitors : ℕ) (x : Torus b.side)
    (U : Set (Torus b.side)) (R : ℝ) (i : I) :
    rel a c ⁻¹' warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i =
      read a c ⁻¹' warmTransportFixedCutTerminalWindow b T k a c r reg clearance cap visitors x U R i := by
  ext p
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [← warmTransportCanonicalLoopSitePass_relabel b T k r reg clearance cap visitors x a c
    (fun _ ↦ false) p, not_canonicalWholePeriodDiameterFail_relabel]
  have hPos : canonicalPhaseZeroPosition b i (rel a c p) = (read a c p).1.2 (a i) :=
    relabelConfiguration_apply b a p.1.2 i
  rw [hPos]

set_option maxHeartbeats 1700000 in
private theorem sum_eligibleFixedCutTerminalWindow_le_candidate
    (v : Interaction) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (site : Fin 3 → Fin N) (cell : Fin 3 → Fin n)
    (reg clearance : ℝ) (cap visitors : ℕ) {w R : ℝ} (hw₀ : 0 ≤ w) (hw : w ≤ 1 / 2)
    (hR₀ : 0 ≤ R) (hSide : R < b.side.val / 2) (hR : R < w * torusMeshWidth b.side N)
    (hRr : R ≤ torusMeshWidth b.side N) (hPair : 2 * R ≤ torusMeshWidth b.side N)
    (hClear : clearance ≤ torusMeshWidth b.side N)
    (hReg : ∀ j, goodSiteOscillationCutoff reg j < b.side.val / 2)
    (a c : P) (m : M) :
    let r := torusMeshWidth b.side N
    let x := torusMeshCenter b.side site
    let U := torusTerminalCube b.side site w cell
    (∑ i : I, if Eligible (a.symm * c) (halfPieces k) (m ∘ a) i then
      fixedTwoCutLoopMeasure b v (d).val a c
        (rel a c ⁻¹' warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i)
      else 0) ≤ warmTransportCanonicalStitchCandidateMass b T k v r reg clearance cap visitors
        (torusMeshCell b.side site) U a c m := by
  intro r x U
  let s := stitch a c m
  let E (i : I) := warmTransportFixedCutTerminalWindow b T k a c r reg clearance cap visitors x U R i
  simp_rw [preimage_warmTransportCanonicalTerminalEvent_relabel]
  rw [← Finset.sum_filter]
  change (∑ i ∈ s.active, _) ≤ _
  rw [← Finset.sum_attach]
  change (∑ i : s.Active, _) ≤ _
  unfold warmTransportCanonicalStitchCandidateMass
  by_cases h : Nonempty s.Active
  · rw [dite_eq_left h]
    let fill := s.canonicalFreezeFill (Classical.choice h)
    apply s.sum_twoCut_certifiedTerminalEvent_le_warmTransportClosedCandidateTerminalMass v hN hn site cell
      reg clearance cap visitors fill hw hR₀ hSide hR hRr hPair hClear x (fun i ↦ E i.val)
      (fun i ↦ measurableSet_warmTransportFixedCutTerminalWindow b T k a c r reg clearance cap visitors x U
        (measurableSet_torusTerminalCube b.side site w cell) R i.val)
    intro p i hp
    obtain ⟨hHit, hPass, hWindow⟩ := hp
    have hSite : s.WarmTransportCanonicalSitePass r reg clearance cap visitors (s.reconstructPhysicalFreeze p) x :=
      hPass
    have hp₀ : s.physicalFreezeEnds p.1 i 0 = (s.reconstructPhysicalFreeze p).1.2 (a i.val) := by
      rw [← s.physicalFreezeMark_vertex p i 0, s.physicalFreezeVertex_eq_reconstruct, s.physicalFreezeMark_index]
      exact relabelConfiguration_apply b s.first _ i.val
    have hHit' : s.physicalFreezeEnds p.1 i 0 ∈ U := hp₀ ▸ hHit
    have hHome := torusTerminalCube_subset_meshCell b.side hN hn site cell hw₀ hw hHit'
    exact ⟨s.warmTransportPhysicalSitePass_of_reconstructed r reg clearance cap visitors p x hReg
      hSite.1 hSite.2.1 hSite.2.2.1 hSite.2.2.2, hHit',
      sparseField_torusMeshCell_dist_center_le b.side hN site hHome, hWindow⟩
  · rw [dite_eq_right h]
    let _ : IsEmpty s.Active := not_nonempty_iff.mp h
    simp

private theorem canonicalLoopMeasure_warmTransportEligibleEvent
    (v : Interaction) (m : M) (i : I) {C : Set (CanonicalLoopSample b)} (hC : MeasurableSet C) :
    canonicalLoopMeasure b v T (C ∩ {p | Eligible p.1 (halfPieces k) m i}) =
      wholePeriodCanonicalNormalization b v T * ∑ a : P, ∑ c : P,
        if Eligible (a.symm * c) (halfPieces k) m i then
          fixedTwoCutLoopMeasure b v (d).val a c (rel a c ⁻¹' C) else 0 := by
  let E : Set (CanonicalLoopSample b) := {p | Eligible p.1 (halfPieces k) m i}
  have hE : MeasurableSet E :=
    measurable_fst (MeasurableSet.of_discrete (s := {σ : P | Eligible σ (halfPieces k) m i}))
  have hFac : ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) = (b.particles.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), ENNReal.ofReal_natCast]
  change canonicalLoopMeasure b v T (C ∩ E) = _
  rw [canonicalLoopMeasure_eq_twoCutSum, wholePeriodCanonicalNormalization]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, mul_assoc, hFac]
  congr 1
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [Measure.map_apply (measurable_const.prodMk (loopSampleRelabelSecondCut b a).measurable) (hC.inter hE)]
  change fixedTwoCutLoopMeasure b v (d).val a c (rel a c ⁻¹' (C ∩ E)) = _
  by_cases h : Eligible (a.symm * c) (halfPieces k) m i
  · rw [ite_eq_left h]
    congr 1
    ext p
    exact and_iff_left h
  · rw [ite_eq_right h, show rel a c ⁻¹' (C ∩ E) = ∅ by
      ext p
      exact ⟨fun hp ↦ h hp.2, False.elim⟩, measure_empty]

set_option maxHeartbeats 1800000 in
/-- The actual normalized candidate mass includes all canonical eligible short
windows at passing sites. Each original two-cut and Bernoulli factor is retained. -/
theorem sum_eligible_canonicalTerminalEvent_le_wholePeriodCanonicalCandidateTerminalMass
    (v : Interaction) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (site : Fin 3 → Fin N) (cell : Fin 3 → Fin n)
    (reg clearance : ℝ) (cap visitors : ℕ) {w R : ℝ} (hw₀ : 0 ≤ w) (hw : w ≤ 1 / 2)
    (hR₀ : 0 ≤ R) (hSide : R < b.side.val / 2) (hR : R < w * torusMeshWidth b.side N)
    (hRr : R ≤ torusMeshWidth b.side N) (hPair : 2 * R ≤ torusMeshWidth b.side N)
    (hClear : clearance ≤ torusMeshWidth b.side N)
    (hReg : ∀ j, goodSiteOscillationCutoff reg j < b.side.val / 2) (α : ℝ) :
    let r := torusMeshWidth b.side N
    let x := torusMeshCenter b.side site
    let U := torusTerminalCube b.side site w cell
    (∑ m : M, wholePeriodCanonicalMarkWeight b α m * ∑ i : I,
      canonicalLoopMeasure b v T
        (warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i ∩
          {p | Eligible p.1 (halfPieces k) m i})) ≤
      wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α
        (torusMeshCell b.side site) U := by
  intro r x U
  let C (i : I) := warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i
  let W (m : M) := wholePeriodCanonicalMarkWeight b α m
  let norm := wholePeriodCanonicalNormalization b v T
  let H (m : M) (i : I) (a c : P) :=
    if Eligible (a.symm * c) (halfPieces k) m i then fixedTwoCutLoopMeasure b v (d).val a c (rel a c ⁻¹' C i)
    else 0
  have hRead (m : M) (i : I) :
      canonicalLoopMeasure b v T (C i ∩ {p | Eligible p.1 (halfPieces k) m i}) =
        norm * ∑ a : P, ∑ c : P, H m i a c :=
    canonicalLoopMeasure_warmTransportEligibleEvent b T k v m i
      (measurableSet_warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U
        (measurableSet_torusTerminalCube b.side site w cell) R i)
  change (∑ m : M, W m * ∑ i : I,
    canonicalLoopMeasure b v T (C i ∩ {p | Eligible p.1 (halfPieces k) m i})) ≤ _
  simp_rw [hRead, ← Finset.mul_sum]
  have hSwap : (∑ m : M, W m * (norm * ∑ i : I, ∑ a : P, ∑ c : P, H m i a c)) =
      norm * ∑ a : P, ∑ c : P, ∑ m : M, W m * ∑ i : I, H m i a c := by
    simp_rw [mul_left_comm (W _), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    let J (m : M) (i : I) (a c : P) := W m * H m i a c
    change (∑ m : M, ∑ i : I, ∑ a : P, ∑ c : P, J m i a c) =
      ∑ a : P, ∑ c : P, ∑ m : M, ∑ i : I, J m i a c
    have hMove (m : M) : (∑ i : I, ∑ a : P, ∑ c : P, J m i a c) =
        ∑ a : P, ∑ c : P, ∑ i : I, J m i a c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [hMove]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hSwap, wholePeriodCanonicalCandidateTerminalMass]
  apply mul_le_mul' le_rfl
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  let f (m : M) := W m * warmTransportCanonicalStitchCandidateMass b T k v r reg clearance cap visitors
    (torusMeshCell b.side site) U a c m
  let e : M ≃ M := Equiv.arrowCongr a (Equiv.refl Bool)
  change _ ≤ ∑ m : M, f m
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_le_sum
  intro m _
  have hm : e m ∘ a = m := funext fun i ↦ congrArg m (a.symm_apply_apply i)
  -- The mark law only depends on the number of true marks and is invariant
  -- under the relabelling of the second cut.
  have hMark : W (e m) = W m := by
    unfold W wholePeriodCanonicalMarkWeight cuttingLabelProbability
    congr 2
    exact Equiv.prod_comp a.symm (fun i ↦ if m i then α else 1 - α)
  unfold f
  rw [hMark]
  apply mul_le_mul' le_rfl
  have hBound := sum_eligibleFixedCutTerminalWindow_le_candidate b T k v hN hn site cell
    reg clearance cap visitors hw₀ hw hR₀ hSide hR hRr hPair hClear hReg a c (e m)
  simpa only [hm] using hBound

end
end BoseEinstein
