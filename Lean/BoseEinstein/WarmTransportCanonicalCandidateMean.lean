import BoseEinstein.WarmTransportCanonicalCandidateReadout
import BoseEinstein.CanonicalPhysicalWarmLongPopulationUniform

/-! Expected terminal loss from eligibility, diameter, and failed sites. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private measurableSet_canonicalTerminalLongLabel measurable_canonicalTerminalEligibleCount
  from BoseEinstein.CanonicalTerminalLongMarkMass

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
variable (hZ : 0 < interactionPartitionFunction b v T)

local notation "I" => Fin b.particles
local notation "M" => I → Bool
local notation "Ω" => CanonicalLoopSample b
local notation "Y" => CanonicalMarkedLoopSample b
local notation "μ" => canonicalLoopMeasure b v T
local notation "ν" => canonicalMarkedLoopMeasure b v T

private theorem measurableSet_markedEligibleTerminalEvent (i : I) {C : Set Ω} (hC : MeasurableSet C) :
    MeasurableSet {p : Y | p.1 ∈ C ∧ Eligible p.1.1 (halfPieces k) p.2 i} :=
  (measurable_fst hC).inter ((measurable_fst.fst.prodMk measurable_snd)
    (MeasurableSet.of_discrete (s := {q : Equiv.Perm I × M | Eligible q.1 (halfPieces k) q.2 i})))

private theorem ofReal_inv_mul_markedEligibleTerminalEvent
    (α : Icc (0 : ℝ) 1) (i : I) {C : Set Ω} (hC : MeasurableSet C) :
    (ENNReal.ofReal (α : ℝ))⁻¹ * (ν α) {p | p.1 ∈ C ∧ Eligible p.1.1 (halfPieces k) p.2 i} =
      ∑ m : M, wholePeriodCanonicalMarkWeight b α m *
        μ (C ∩ {p | Eligible p.1 (halfPieces k) m i}) := by
  let B (m : M) : Set Ω := C ∩ {p | Eligible p.1 (halfPieces k) m i}
  let S (m : M) : Set Y := B m ×ˢ {m}
  have hB (m : M) : MeasurableSet (B m) :=
    hC.inter (measurable_fst (MeasurableSet.of_discrete
      (s := {σ : Equiv.Perm I | Eligible σ (halfPieces k) m i})))
  have hS : Pairwise (fun a c ↦ Disjoint (S a) (S c)) := by
    intro a c hac
    refine Set.disjoint_left.mpr fun p hp hq ↦ hac ?_
    exact (mem_singleton_iff.mp hp.2).symm.trans (mem_singleton_iff.mp hq.2)
  have hUnion : {p : Y | p.1 ∈ C ∧ Eligible p.1.1 (halfPieces k) p.2 i} = ⋃ m, S m := by
    ext p
    simp [S, B]
  rw [hUnion, measure_iUnion hS (fun m ↦ (hB m).prod (measurableSet_singleton m)), tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (ν α) (S m) = μ (B m) * markLaw α {m} from Measure.prod_prod (B m) {m},
    markLaw_singleton_eq_cuttingLabelProbability, wholePeriodCanonicalMarkWeight]
  ac_rfl

/-- Expected number of long canonical labels lost to the chronological
diameter test, per unit terminal volume. -/
def warmTransportCanonicalTerminalDiameterCost (U : Set (Torus b.side)) (R : ℝ) : ℝ :=
  ∑ i : I, (μ).real {p | i ∈ canonicalTerminalLargeDiameterLabels b T U (halfPieces k) k R p} /
    (volume : Measure (Torus b.side)).real U

/-- Probability that the exact canonical site fails one of the four freeze tests. -/
def warmTransportCanonicalSiteFailure (r reg clearance : ℝ) (cap visitors : ℕ) (x : Torus b.side) : ℝ :=
  (μ).real {p | ¬WarmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x p}

private theorem measure_markedEligibleTerminalEvent_le
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (i : I) {C : Set Ω} (hC : MeasurableSet C) :
    (ν α) {p | p.1 ∈ C ∧ Eligible p.1.1 (halfPieces k) p.2 i} ≤ ENNReal.ofReal (α : ℝ) * μ C := by
  let B : Set Y := {p | p.2 i = true}
  have hB : MeasurableSet B :=
    measurable_snd (MeasurableSet.of_discrete (s := {m : M | m i = true}))
  have hMap := map_canonicalMarkedLoopMeasure_root b v T α hα i
  change ((ENNReal.ofReal (α : ℝ))⁻¹ • (ν α).restrict B).map Prod.fst = μ at hMap
  have hMass := congrArg (fun θ : Measure Ω ↦ θ C) hMap
  rw [Measure.map_apply measurable_fst hC, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_fst hC)] at hMass
  calc
    _ ≤ (ν α) (Prod.fst ⁻¹' C ∩ B) := measure_mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    _ = _ := by
      rw [← hMass, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hα).ne'
        ENNReal.ofReal_ne_top, one_mul]

private theorem integral_markedEligibleTerminalCount_eq_mass
    (α : Icc (0 : ℝ) 1) (C : I → Set Ω) (hC : ∀ i, MeasurableSet (C i)) :
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
    (∫ p, ∑ i : I, if p.1 ∈ C i ∧ Eligible p.1.1 (halfPieces k) p.2 i then (1 : ℝ) else 0 ∂ν α) =
      ∑ i : I, (ν α).real {p | p.1 ∈ C i ∧ Eligible p.1.1 (halfPieces k) p.2 i} := by
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure (markLaw (ι := I) α) := by unfold markLaw; infer_instance
  let _ : IsProbabilityMeasure (ν α) := by unfold canonicalMarkedLoopMeasure; infer_instance
  let E (i : I) : Set Y := {p | p.1 ∈ C i ∧ Eligible p.1.1 (halfPieces k) p.2 i}
  have hE (i : I) := measurableSet_markedEligibleTerminalEvent b k i (hC i)
  have hEq (i : I) (p : Y) :
      (if p.1 ∈ C i ∧ Eligible p.1.1 (halfPieces k) p.2 i then (1 : ℝ) else 0) = (E i).indicator 1 p := by
    simp only [Set.indicator, E, mem_ofPred_eq, Pi.one_apply]
  simp_rw [hEq]
  have hInt (i : I) : Integrable ((E i).indicator 1) (ν α) :=
    (integrable_const (1 : ℝ)).indicator (hE i)
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hInt i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hE i)]
  change (∫ _ : Y in E i, (1 : ℝ) ∂ν α) = (ν α).real (E i)
  rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ]
  rfl

include hZ in
set_option maxHeartbeats 2400000 in
/-- A terminal cube's exact normalized candidate mass is bounded below by
its canonical long-cycle density, with separate costs for finite population,
Bernoulli eligibility, long windows, and failed local tests. -/
theorem wholePeriodCanonicalCandidateTerminalMass_div_volume_ge
    {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (site : Fin 3 → Fin N) (cell : Fin 3 → Fin n)
    (reg clearance : ℝ) (cap visitors : ℕ) {w R : ℝ} (hw₀ : 0 ≤ w) (hw : w ≤ 1 / 2)
    (hR₀ : 0 ≤ R) (hSide : R < b.side.val / 2) (hR : R < w * torusMeshWidth b.side N)
    (hRr : R ≤ torusMeshWidth b.side N) (hPair : 2 * R ≤ torusMeshWidth b.side N)
    (hClear : clearance ≤ torusMeshWidth b.side N)
    (hReg : ∀ j, goodSiteOscillationCutoff reg j < b.side.val / 2)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (target : ℝ) :
    let r := torusMeshWidth b.side N
    let x := torusMeshCenter b.side site
    let U := torusTerminalCube b.side site w cell
    let V := (volume : Measure (Torus b.side)).real U
    let ρ := (b.particles : ℝ) / b.volume
    0 < V →
    target - (canonicalTerminalLongCountDeviation b v T U (halfPieces k) target +
      Real.sqrt (ρ / ((α : ℝ) * V)) + 2 * (halfPieces k : ℝ) * (α : ℝ) * ρ) -
      warmTransportCanonicalTerminalDiameterCost b v T k U R -
      target * warmTransportCanonicalSiteFailure b v T k r reg clearance cap visitors x ≤
    (wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α
      (torusMeshCell b.side site) U).toReal / V := by
  intro r x U V ρ hV
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure (markLaw (ι := I) α) := by unfold markLaw; infer_instance
  let _ : IsProbabilityMeasure (ν α) := by unfold canonicalMarkedLoopMeasure; infer_instance
  let A := (α : ℝ) * V
  let cutoff := halfPieces k
  let Pass (p : Ω) := WarmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x p
  let long (i : I) : Set Ω := {p | i ∈ canonicalTerminalLongLabels b U cutoff p}
  let D (i : I) : Set Ω := {p | i ∈ canonicalTerminalLargeDiameterLabels b T U cutoff k R p}
  let C (i : I) := warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U R i
  let G (i : I) := C i ∩ long i
  let counts (S : I → Set Ω) (p : Y) :=
    ∑ i : I, if p.1 ∈ S i ∧ Eligible p.1.1 cutoff p.2 i then (1 : ℝ) else 0
  let total (p : Y) := canonicalTerminalEligibleCount b U cutoff cutoff p / A
  let good (p : Y) := counts G p / A
  let diam (p : Y) := counts D p / A
  let fail (p : Y) := ({p : Y | ¬Pass p.1}).indicator (fun _ ↦ target) p
  have hA : 0 < A := mul_pos hα hV
  have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w cell
  have hPass : MeasurableSet {p : Ω | Pass p} :=
    measurableSet_warmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x
  have hLong (i : I) : MeasurableSet (long i) := measurableSet_canonicalTerminalLongLabel b hU cutoff i
  have hC (i : I) : MeasurableSet (C i) :=
    measurableSet_warmTransportCanonicalTerminalEvent b T k r reg clearance cap visitors x U hU R i
  have hG (i : I) : MeasurableSet (G i) := (hC i).inter (hLong i)
  have hDiamMem (p : Ω) (i : I) : p ∈ D i ↔ p ∈ long i ∧ canonicalWholePeriodDiameterFail b T k R i p := by
    simp only [D, long, mem_ofPred_eq, canonicalTerminalLargeDiameterLabels, Finset.mem_filter]
  have hD (i : I) : MeasurableSet (D i) := by
    have hSet : D i = long i ∩ {p | canonicalWholePeriodDiameterFail b T k R i p} := Set.ext fun p ↦ hDiamMem p i
    rw [hSet]
    exact (hLong i).inter (measurableSet_canonicalWholePeriodDiameterFail b T k R i)
  have hInt (S : I → Set Ω) (hS : ∀ i, MeasurableSet (S i)) : Integrable (counts S) (ν α) := by
    apply integrable_finsetSum
    intro i _
    let E : Set Y := {p | p.1 ∈ S i ∧ Eligible p.1.1 cutoff p.2 i}
    have hEq : (fun p : Y ↦ if p.1 ∈ S i ∧ Eligible p.1.1 cutoff p.2 i then (1 : ℝ) else 0) =
        E.indicator 1 := by
      funext p
      simp only [Set.indicator, E, mem_ofPred_eq, Pi.one_apply]
    exact hEq ▸ (integrable_const (1 : ℝ)).indicator (measurableSet_markedEligibleTerminalEvent b k i (hS i))
  have hTotal (p : Y) : canonicalTerminalEligibleCount b U cutoff cutoff p = counts long p := by
    unfold canonicalTerminalEligibleCount counts
    rw [show canonicalTerminalLongLabels b U cutoff p.1 =
      Finset.univ.filter (fun i ↦ p.1 ∈ long i) by ext i; simp [long], Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hL : p.1 ∈ long i <;> by_cases hE : Eligible p.1.1 cutoff p.2 i <;> simp [hL, hE, Set.indicator]
  have hTotalInt : Integrable total (ν α) := by
    simpa only [total, hTotal] using (hInt long hLong).div_const A
  have hGoodInt : Integrable good (ν α) := (hInt G hG).div_const A
  have hDiamInt : Integrable diam (ν α) := (hInt D hD).div_const A
  have hFailSet : MeasurableSet {p : Y | ¬Pass p.1} := measurable_fst hPass.compl
  have hFailInt : Integrable fail (ν α) := (integrable_const target).indicator hFailSet
  have hNonneg (S : I → Set Ω) (p : Y) : 0 ≤ counts S p :=
    Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have hPoint (p : Y) : target - |total p - target| - diam p - fail p ≤ good p := by
    by_cases h : Pass p.1
    · have hSplit : counts long p = counts G p + counts D p := by
        unfold counts
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hGood : p.1 ∈ G i ↔ p.1 ∈ long i ∧ ¬canonicalWholePeriodDiameterFail b T k R i p.1 := by
          constructor
          · exact fun hp ↦ ⟨hp.2, hp.1.2.2⟩
          · intro hp
            have hLong' : i ∈ canonicalTerminalLongLabels b U cutoff p.1 := hp.1
            exact ⟨⟨(Finset.mem_filter.mp hLong').2.1, h, hp.2⟩, hp.1⟩
        rw [hGood, hDiamMem]
        by_cases hD' : canonicalWholePeriodDiameterFail b T k R i p.1 <;> simp [hD']
      have hTotal' : total p = good p + diam p := by
        dsimp only [total, good, diam]
        rw [hTotal, hSplit, add_div]
      have hFail : fail p = 0 := indicator_of_notMem (not_not_intro h) _
      rw [hFail, hTotal']
      linarith [neg_abs_le (good p + diam p - target)]
    · have hFail : fail p = target := indicator_of_mem h _
      rw [hFail]
      have hDiam₀ : 0 ≤ diam p := div_nonneg (hNonneg D p) hA.le
      have hGood₀ : 0 ≤ good p := div_nonneg (hNonneg G p) hA.le
      linarith [abs_nonneg (total p - target)]
  have hAbs : Integrable (fun p ↦ |total p - target|) (ν α) := (hTotalInt.sub (integrable_const target)).abs
  have hIntegrated := integral_mono (((integrable_const target).sub hAbs).sub hDiamInt |>.sub hFailInt)
    hGoodInt hPoint
  change (∫ p, target - |total p - target| - diam p - fail p ∂ν α) ≤ _ at hIntegrated
  have hIntSub : Integrable (fun p : Y ↦ target - |total p - target|) (ν α) :=
    (integrable_const target).sub hAbs
  have hIntSubDiam : Integrable (fun p : Y ↦ target - |total p - target| - diam p) (ν α) :=
    hIntSub.sub hDiamInt
  have hUniv : (ν α).real univ = 1 := by simp [Measure.real_def]
  rw [integral_sub hIntSubDiam hFailInt, integral_sub hIntSub hDiamInt,
    integral_sub (integrable_const target) hAbs, integral_const, hUniv, one_smul] at hIntegrated
  have hPopulation := integral_abs_canonicalTerminalEligibleDensity_sub_le b v T hZ hU hV
    (le_rfl : cutoff ≤ cutoff) α hα target
  change (∫ p, |total p - target| ∂ν α) ≤
    canonicalTerminalLongCountDeviation b v T U cutoff target + Real.sqrt (ρ / A) +
      2 * (cutoff : ℝ) * (α : ℝ) * ρ at hPopulation
  have hFailure : (∫ p, fail p ∂ν α) =
      target * warmTransportCanonicalSiteFailure b v T k r reg clearance cap visitors x := by
    unfold fail warmTransportCanonicalSiteFailure
    rw [integral_indicator hFailSet, integral_const, smul_eq_mul]
    have hRestrict : ((ν α).restrict {p : Y | ¬Pass p.1}).real univ =
        (ν α).real (Prod.fst ⁻¹' {p : Ω | Pass p}ᶜ) := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
      rfl
    have hFst : MeasurePreserving (Prod.fst : Y → Ω) (ν α) μ := measurePreserving_fst
    rw [hRestrict, hFst.measureReal_preimage hPass.compl.nullMeasurableSet]
    exact mul_comm _ _
  have hDiamBound : (∫ p, diam p ∂ν α) ≤ warmTransportCanonicalTerminalDiameterCost b v T k U R := by
    change (∫ p, counts D p / A ∂ν α) ≤ _
    rw [integral_div, integral_markedEligibleTerminalCount_eq_mass b v T k hZ α D hD,
      Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hMeasure := measure_markedEligibleTerminalEvent_le b v T k α hα i (hD i)
    have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hMeasure
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le] at hReal
    change _ / A ≤ (μ).real (D i) / V
    apply (div_le_div_iff₀ hA hV).mpr
    have hScaled := mul_le_mul_of_nonneg_right hReal hV.le
    simpa only [A, Measure.real_def, mul_left_comm, mul_assoc] using hScaled
  have hGoodBound : (∫ p, good p ∂ν α) ≤
      (wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α
        (torusMeshCell b.side site) U).toReal / V := by
    let mass := wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α
      (torusMeshCell b.side site) U
    have hMassFin : mass ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (wholePeriodCanonicalCandidateTerminalMass_le_density_mul_volume b T k v r reg clearance cap visitors
        hZ hα α.property.2 (torusMeshCell b.side site) U (measurableSet_torusMeshCell b.side site) hU)
    have hRead := sum_eligible_canonicalTerminalEvent_le_wholePeriodCanonicalCandidateTerminalMass
      b T k v hN hn site cell reg clearance cap visitors hw₀ hw hR₀ hSide hR hRr hPair hClear hReg (α : ℝ)
    have hSum : (ENNReal.ofReal (α : ℝ))⁻¹ *
        ∑ i : I, (ν α) {p | p.1 ∈ G i ∧ Eligible p.1.1 cutoff p.2 i} ≤ mass := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i : I, (ENNReal.ofReal (α : ℝ))⁻¹ *
          (ν α) {p | p.1 ∈ C i ∧ Eligible p.1.1 cutoff p.2 i} :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl (measure_mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
        _ ≤ mass := by
          have hSection (i : I) : (ENNReal.ofReal (α : ℝ))⁻¹ *
              (ν α) {p | p.1 ∈ C i ∧ Eligible p.1.1 cutoff p.2 i} =
                ∑ m : M, wholePeriodCanonicalMarkWeight b α m *
                  μ (C i ∩ {p | Eligible p.1 cutoff m i}) :=
            ofReal_inv_mul_markedEligibleTerminalEvent b v T k α i (hC i)
          rw [Finset.sum_congr rfl (fun i _ ↦ hSection i)]
          rw [Finset.sum_comm]
          simpa only [Finset.mul_sum] using hRead
    have hReal := ENNReal.toReal_mono hMassFin hSum
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hα.le, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hReal
    change (∫ p, counts G p / A ∂ν α) ≤ mass.toReal / V
    rw [integral_div, integral_markedEligibleTerminalCount_eq_mass b v T k hZ α G hG]
    rw [div_mul_eq_div_div, div_eq_inv_mul (∑ i : I, (ν α).real _) (α : ℝ)]
    exact div_le_div_of_nonneg_right hReal hV.le
  rw [hFailure] at hIntegrated
  change target - (canonicalTerminalLongCountDeviation b v T U cutoff target +
    Real.sqrt (ρ / A) + 2 * (cutoff : ℝ) * (α : ℝ) * ρ) -
    warmTransportCanonicalTerminalDiameterCost b v T k U R -
    target * warmTransportCanonicalSiteFailure b v T k r reg clearance cap visitors x ≤ _
  linarith only [hIntegrated, hPopulation, hDiamBound, hGoodBound]

end
end BoseEinstein
