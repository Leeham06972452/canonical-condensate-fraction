import BoseEinstein.WarmTransportJointCandidateWindow
import BoseEinstein.WarmTransportCanonicalCandidateReadout

/-! Joint compact shortage transferred to the original canonical marked law. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private warmTransportFixedCutTerminalWindow measurableSet_warmTransportFixedCutTerminalWindow
  canonicalTwoCutRelabel preimage_warmTransportCanonicalTerminalEvent_relabel
  from BoseEinstein.WarmTransportCanonicalCandidateReadout

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "I" => Fin b.particles
local notation "B" => WarmTransportClosedBranch b
local notation "Y" => CanonicalMarkedLoopSample b
local notation "Ω" => WarmTransportClosedEnvironment b T k
local notation "st[" a "]" => wholePeriodCanonicalStitch b T k (Prod.fst a) (Prod.fst (Prod.snd a)) (Prod.snd (Prod.snd a))
local notation "Z" => LabelledEndpoints b × WholePeriodPathArray b
local notation "rec[" a "]" => WarmTransportClosedBranchRecord b T k a
local notation "d" => wholePeriodCanonicalHalfTime T
local notation "branch" => warmTransportClosedBranchMeasure b T k v r reg clearance cap visitors
local notation "μ" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors
local notation "candidate" => warmTransportEnvironmentCandidateHomeCount b T k r

/-- Original, eligible marks that pass the site tests and whose actual
chronological windows meet the short-diameter cutoff. -/
def warmTransportCanonicalCertifiedCount (x : X) (U : Set X) (R : ℝ) (p : Y) : ℝ≥0∞ :=
  ∑ i : I, if Eligible p.1.1 (halfPieces k) p.2 i then
    (warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i).indicator 1 p.1 else 0

theorem measurable_warmTransportCanonicalCertifiedCount (x : X) {U : Set X}
    (hU : MeasurableSet U) (R : ℝ) :
    Measurable (warmTransportCanonicalCertifiedCount b T k r reg clearance cap visitors x U R) := by
  apply Finset.measurable_fun_sum
  intro i _
  have hEligible : MeasurableSet {p : Y | Eligible p.1.1 (halfPieces k) p.2 i} :=
    (measurable_fst.fst.prodMk measurable_snd) (MeasurableSet.of_discrete (s :=
      {p : Equiv.Perm I × (I → Bool) | Eligible p.1 (halfPieces k) p.2 i}))
  exact Measurable.ite hEligible
    ((measurable_const.indicator (measurableSet_warmTransportCanonicalTerminalEvent b T k r reg clearance
      cap visitors x U hU R i)).comp measurable_fst) measurable_const

private theorem warmTransportCanonicalCertifiedCount_stitch (a : B) (p : LoopPathSample b)
    (x : X) (U : Set X) (R : ℝ) :
    warmTransportCanonicalCertifiedCount b T k r reg clearance cap visitors x U R
      (canonicalTwoCutRelabel b a.1 a.2.1 p, a.2.2 ∘ a.1) =
    ∑ i : (st[a]).Active,
      (warmTransportFixedCutTerminalWindow b T k a.1 a.2.1 r reg clearance cap visitors x U R i.val).indicator
        (1 : Z → ℝ≥0∞) (fixedTwoCutChronologicalPaths b d a.1 a.2.1 p) := by
  unfold warmTransportCanonicalCertifiedCount
  rw [← Finset.sum_filter]
  change (∑ i ∈ (st[a]).active, _) = _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  have hMem : canonicalTwoCutRelabel b a.1 a.2.1 p ∈
      warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i.val ↔
      fixedTwoCutChronologicalPaths b d a.1 a.2.1 p ∈
      warmTransportFixedCutTerminalWindow b T k a.1 a.2.1 r reg clearance cap visitors x U R i.val := by
    change p ∈ (canonicalTwoCutRelabel b a.1 a.2.1) ⁻¹'
      warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i.val ↔
      p ∈ fixedTwoCutChronologicalPaths b d a.1 a.2.1 ⁻¹'
        warmTransportFixedCutTerminalWindow b T k a.1 a.2.1 r reg clearance cap visitors x U R i.val
    rw [preimage_warmTransportCanonicalTerminalEvent_relabel]
  by_cases hi : canonicalTwoCutRelabel b a.1 a.2.1 p ∈
      warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i.val
  · rw [indicator_of_mem hi, indicator_of_mem (hMem.mp hi)]
    rfl
  · rw [indicator_of_notMem hi, indicator_of_notMem (fun h ↦ hi (hMem.mpr h))]

/-- Joint insufficient compact supply in the exact warm environment is
bounded by the corresponding joint shortage of certified original marks. -/
theorem measure_warmTransportClosedEnvironment_candidateShortage_le_canonical
    {J : Type*} [Fintype J] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site : J → Fin 3 → Fin m) (cell : J → Fin 3 → Fin n)
    (hRadius : r = torusMeshWidth b.side m) {w R : ℝ} (hw₀ : 0 ≤ w) (hw : w ≤ 1 / 2)
    (hR₀ : 0 ≤ R) (hSide : R < b.side.val / 2) (hR : R < w * r) (hRr : R ≤ r) (hPair : 2 * R ≤ r)
    (hClear : clearance ≤ r) (hReg : ∀ j, goodSiteOscillationCutoff reg j < b.side.val / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    (α : Icc (0 : ℝ) 1) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) (quota : ℕ) :
    μ α q {z | ∀ j, candidate (torusMeshCell b.side (site j)) z < (quota : ℝ≥0∞)} ≤
      canonicalMarkedLoopMeasure b v T α {p | ∀ j,
        warmTransportCanonicalCertifiedCount b T k r reg clearance cap visitors (torusMeshCenter b.side (site j))
          (torusTerminalCube b.side (site j) w (cell j)) R p < (quota : ℝ≥0∞)} := by
  let home (j : J) := torusMeshCell b.side (site j)
  let U (j : J) := torusTerminalCube b.side (site j) w (cell j)
  let x (j : J) := torusMeshCenter b.side (site j)
  have hHome (j : J) : MeasurableSet (home j) := measurableSet_torusMeshCell _ _
  have hU (j : J) : MeasurableSet (U j) := measurableSet_torusTerminalCube _ _ _ _
  let A : Set Ω := {z | ∀ j, candidate (home j) z < (quota : ℝ≥0∞)}
  let C : Set Y := {p | ∀ j,
    warmTransportCanonicalCertifiedCount b T k r reg clearance cap visitors (x j) (U j) R p < (quota : ℝ≥0∞)}
  let ABranch (a : B) : Set rec[a] := Sigma.mk a ⁻¹' A
  let D (a : B) : Set (LoopPathSample b) :=
    (fun p ↦ (canonicalTwoCutRelabel b a.1 a.2.1 p, a.2.2 ∘ a.1)) ⁻¹' C
  let weight (a : B) := wholePeriodCanonicalNormalization b v T *
    ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ (α : ℝ)) a.2.2)
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      (measurable_warmTransportEnvironmentCandidateHomeCount b T k r (hHome j)) measurable_const
  have hC : MeasurableSet C := by
    simp only [C, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      (measurable_warmTransportCanonicalCertifiedCount b T k r reg clearance cap visitors (x j) (hU j) R)
        measurable_const
  have hABranch (a : B) : MeasurableSet (ABranch a) := (measurableEmbedding_deletionSigmaMk a).measurable hA
  let two (a : B) := fixedTwoCutLoopMeasure b v (d).val a.1 a.2.1
  have hBranch (a : B) : branch q a (ABranch a) ≤ two a (D a) := by
    let s := st[a]
    let E (j : J) (i : s.Active) :=
      warmTransportFixedCutTerminalWindow b T k a.1 a.2.1 r reg clearance cap visitors (x j) (U j) R i.val
    have hE (j : J) (i : s.Active) : MeasurableSet (E j i) :=
      measurableSet_warmTransportFixedCutTerminalWindow b T k a.1 a.2.1 r reg clearance cap visitors
        (x j) (U j) (hU j) R i.val
    have hRead : D a = {p | ∀ j, (∑ i : s.Active, (E j i).indicator (1 : Z → ℝ≥0∞)
        (fixedTwoCutChronologicalPaths b d a.1 a.2.1 p)) < (quota : ℝ≥0∞)} := by
      ext p
      simp only [D, C, mem_preimage, mem_ofPred_eq, warmTransportCanonicalCertifiedCount_stitch, E, s]
    by_cases h : Nonempty s.Active
    · let fill := s.canonicalFreezeFill h.some
      let Tags := Finset.powerset (Finset.univ : Finset s.Active)
      let law (F : Tags) := s.warmTransportPhysicalClosedRecordLaw F.val v r reg clearance cap visitors fill q
      let Q (F : Tags) : Set (s.PhysicalFreezeBranchRecord F.val) := {z | ∀ j,
        s.warmTransportObservedTerminalCount F.val r (fun _ ↦ false) (home j) univ z < (quota : ℝ≥0∞)}
      have hMeanF (F : Tags) := wholePeriodCanonicalClosedSupportedMean_ae_of_diagonal b T k v r reg clearance
        cap visitors hMean a.1 a.2.1 a.2.2 F.val fill
      have hEval : branch q a (ABranch a) = ∑ F : Tags, ∑ sel : RemainingArm F.val → Bool, law F sel (Q F) := by
        rw [warmTransportClosedBranchMeasure, dite_eq_left h, Measure.map_apply measurable_inr (hABranch a),
          deletionSigmaEnvironment, Measure.finsetSum_apply, Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro F _
        apply Finset.sum_congr rfl
        intro sel _
        rw [one_smul, Measure.map_apply (measurableEmbedding_deletionSigmaMk (⟨F, sel⟩ :
          WarmTransportClosedSelectionIndex b T k a)).measurable (measurable_inr (hABranch a))]
        rfl
      have hSummed : branch q a (ABranch a) =
          ∑ F : Tags, ((s.physicalFreezeBranchLaw v r reg clearance cap visitors F.val fill).map Prod.fst) (Q F) := by
        rw [hEval]
        apply Finset.sum_congr rfl
        intro F _
        rw [← Measure.finsetSum_apply]
        exact congrArg (fun measure : Measure (s.PhysicalFreezeBranchRecord F.val) ↦ measure (Q F))
          (s.sum_warmTransportPhysicalClosedRecordLaw_eq_marginal F.val v r reg clearance cap visitors fill
            hRange hr hε hq hq₁ hScale hSmall (hMeanF F))
      rw [hSummed]
      rw [show (∑ F : Tags, ((s.physicalFreezeBranchLaw v r reg clearance cap visitors F.val fill).map Prod.fst) (Q F)) =
          s.fullyLiftedFreezeMeasure v {p | ∀ j,
            s.warmTransportLiftedCandidateHomeCount r reg clearance cap visitors fill (home j) p < (quota : ℝ≥0∞)}
        from s.sum_warmTransportFrozenCandidateHomeShortage_eq_lifted v r reg clearance cap visitors fill home hHome quota,
        hRead]
      apply s.measure_warmTransportLiftedCandidateHomeShortage_le_twoCut v r reg clearance cap visitors fill
        hm hn site cell hRadius hw hR₀ hSide hR hRr hPair hClear E hE quota
      intro p j i hi
      obtain ⟨hHit, hPass, hWindow⟩ := hi
      have hPos : s.physicalFreezeEnds p.1 i 0 = (s.reconstructPhysicalFreeze p).1.2 (a.1 i.val) := by
        rw [← s.physicalFreezeMark_vertex p i 0, s.physicalFreezeVertex_eq_reconstruct, s.physicalFreezeMark_index]
        exact relabelConfiguration_apply b s.first _ i.val
      have hHit' : s.physicalFreezeEnds p.1 i 0 ∈ U j := hPos ▸ hHit
      have hLocal := sparseField_torusMeshCell_dist_center_le b.side hm (site j)
        (torusTerminalCube_subset_meshCell b.side hm hn (site j) (cell j) hw₀ hw hHit')
      exact ⟨s.warmTransportPhysicalSitePass_of_reconstructed r reg clearance cap visitors p (x j) hReg
        hPass.1 hPass.2.1 hPass.2.2.1 hPass.2.2.2, hHit', hRadius.symm ▸ hLocal, hWindow⟩
    · let _ : IsEmpty s.Active := not_nonempty_iff.mp h
      by_cases hQuota : ∀ j : J, (0 : ℝ≥0∞) < (quota : ℝ≥0∞)
      · have hD : D a = univ := by
          rw [hRead]
          ext p
          simp only [mem_ofPred_eq, Finset.sum_of_isEmpty, mem_univ]
          exact iff_of_true hQuota trivial
        rw [hD]
        exact (measure_mono (subset_univ _)).trans_eq
          (warmTransportClosedBranchMeasure_univ b T k v r reg clearance cap visitors hRange hr
            hε hq hq₁ hScale hSmall hMean a)
      · have hEmpty : Sum.inl ⁻¹' ABranch a = (∅ : Set s.LiftedFreezeSample) := by
          ext p
          simp only [mem_preimage, ABranch, A, mem_ofPred_eq, warmTransportEnvironmentCandidateHomeCount,
            hQuota, mem_empty_iff_false]
        rw [warmTransportClosedBranchMeasure, dite_eq_right h, Measure.map_apply measurable_inl (hABranch a),
          hEmpty, measure_empty]
        exact zero_le
  have hCanon : canonicalMarkedLoopMeasure b v T α C = ∑ a : B, weight a * two a (D a) := by
    let f := C.indicator (1 : Y → ℝ≥0∞)
    have hF : Measurable f := measurable_const.indicator hC
    rw [← setLIntegral_one, ← lintegral_indicator hC]
    change (∫⁻ p, f p ∂canonicalMarkedLoopMeasure b v T α) = _
    rw [lintegral_canonicalMarkedLoopMeasure_eq_stitchLabels b v T α hZ hF]
    simp only [Fintype.sum_prod_type, weight, mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    apply congrArg (ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ (α : ℝ)) m) * ·)
    let read (p : LoopPathSample b) : Y := (canonicalTwoCutRelabel b a c p, m ∘ a)
    have hRead : Measurable read := (measurable_const.prodMk (loopSampleRelabelSecondCut b a).measurable).prodMk
      measurable_const
    change (∫⁻ p, (C.indicator (1 : Y → ℝ≥0∞)) (read p) ∂two (a, c, m)) = _
    rw [show (fun p ↦ (C.indicator (1 : Y → ℝ≥0∞)) (read p)) = (D (a, c, m)).indicator 1 from rfl,
      lintegral_indicator (hRead hC)]
    exact setLIntegral_one (D (a, c, m))
  change deletionSigmaEnvironment weight (branch q) A ≤ canonicalMarkedLoopMeasure b v T α C
  rw [hCanon, deletionSigmaEnvironment, Measure.finsetSum_apply]
  apply Finset.sum_le_sum
  intro a _
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurableEmbedding_deletionSigmaMk a).measurable hA]
  exact mul_le_mul' le_rfl (hBranch a)

end
end BoseEinstein
