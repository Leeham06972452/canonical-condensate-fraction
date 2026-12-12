import BoseEinstein.WarmTransportClosedPositiveLaw

/-! The actual closed physical selections have the joint mark inclusion bound. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private withDensity_finsetSum from BoseEinstein.DeletionTransportTerminalSelectionCoupling
open private map_physicalFreezeBranchLaw_fst from BoseEinstein.WarmTransportClosedPositiveLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "R" => RemainingArm F
local notation "V" => (R → Bool)
local notation "G" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "S" => OpenArmLocalVertexFreezeGeometry.validRecords (G) Finset.univ F s.physicalFreezeEnds fill
local notation "weight" => s.physicalFreezeRecordDensity F v fill
local notation "K" => s.physicalFreezeSurvivorKernel F v r reg clearance cap visitors fill
local notation "mutual" => s.physicalFreezeMutualDensity F v
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "normalized" => s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill
local notation "law" => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "density" => s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill
local notation "W" => s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill
local notation "ν" => s.warmTransportClosedSelectionReference F
local notation "prior" => Measure.map Prod.fst (s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill)
local notation "marginalDensity" => (fun z : Z ↦ Set.indicator S weight z * ∫⁻ u, mutual (z, u) ∂K z)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The joint inclusion estimate holds simultaneously for every group of arms
in almost every frozen record. -/
theorem ae_sum_warmTransportClosedSelectionWeight_jointSelection_le
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, z ∈ S → weight z ≠ 0 → (∏ j : R, tested z j univ) ≠ 0 →
      ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1, (∫ u, s.freezeMutualDeficit F v e
        (fun j ↦ u j.val) ∂normalized z) ≤ ε) :
    ∀ᵐ z ∂ν, ∀ J : Finset R,
      (∑ sel : V, if ∀ j ∈ J, sel j = true then density q sel z else 0) ≤
        ENNReal.ofReal ((3 * q) ^ J.card) * marginalDensity z := by
  filter_upwards [hMean] with z hz
  intro J
  let keep (sel : V) := ∀ j ∈ J, sel j = true
  let f (sel : V) := if keep sel then density q sel z else 0
  change (∑ sel : V, f sel) ≤ _
  let base := (S).indicator weight z * ∏ j : R, tested z j univ
  have hFactor (sel : V) : f sel = base * ENNReal.ofReal (if keep sel then W z q sel else 0) := by
    by_cases h : keep sel <;> simp [f, h, base, warmTransportClosedSelectionWeight]
  simp_rw [hFactor]
  rw [← Finset.mul_sum]
  by_cases hBase : base = 0
  · simp [hBase]
  have hValid : z ∈ S := by
    by_contra h
    exact hBase (by rw [show base = (S).indicator weight z * ∏ j : R, tested z j univ from rfl,
      indicator_of_notMem h, zero_mul])
  have hWeight : weight z ≠ 0 := by
    intro h
    exact hBase (by rw [show base = (S).indicator weight z * ∏ j : R, tested z j univ from rfl,
      indicator_of_mem hValid, h, zero_mul])
  have hTest : (∏ j : R, tested z j univ) ≠ 0 := by
    intro h
    exact hBase (by rw [show base = (S).indicator weight z * ∏ j : R, tested z j univ from rfl,
      h, mul_zero])
  obtain ⟨hIntegral, hPositive, hInclusion⟩ := s.physicalFreezePositiveExpansion
    F v r reg clearance cap visitors fill hRange hr z hε hq hq₁ hScale hSmall (hz hValid hWeight hTest)
  have hD : marginalDensity z = base * ∑ sel : V, ENNReal.ofReal (W z q sel) := by
    dsimp only [base]
    rw [hIntegral, ← mul_assoc]
  have hSum : 0 < ∑ sel : V, W z q sel :=
    Finset.sum_pos (fun sel _ ↦ hPositive sel) Finset.univ_nonempty
  have hBound := (div_le_iff₀ hSum).mp (hInclusion J)
  change _ ≤ ENNReal.ofReal ((3 * q) ^ J.card) * marginalDensity z
  rw [← ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ ite_nonneg (hPositive sel).le le_rfl), hD]
  calc
    _ ≤ base * ENNReal.ofReal ((3 * q) ^ J.card * ∑ sel : V, W z q sel) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hBound)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3 * q) ^ J.card),
        ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ (hPositive sel).le)]
      ac_rfl

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- For a prescribed set of unfrozen arms, the mass where all of them are
selected is dominated by the actual closed record marginal. -/
theorem sum_warmTransportPhysicalClosedRecordLaw_jointSelection_le
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, z ∈ S → weight z ≠ 0 → (∏ j : R, tested z j univ) ≠ 0 →
      ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1, (∫ u, s.freezeMutualDeficit F v e
        (fun j ↦ u j.val) ∂normalized z) ≤ ε)
    (J : Finset R) :
    (∑ sel : V, if ∀ j ∈ J, sel j = true then law q sel else 0) ≤
      ENNReal.ofReal ((3 * q) ^ J.card) • prior := by
  let keep (sel : V) := ∀ j ∈ J, sel j = true
  let f (sel : V) (z : Z) := if keep sel then density q sel z else 0
  have hS : MeasurableSet S := (G).measurableSet_recordedSectionValid Finset.univ F
    s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hMu : Measurable mutual := s.measurable_physicalFreezeMutualDensity F v
  have hd : Measurable marginalDensity :=
    ((s.measurable_physicalFreezeRecordDensity F v fill).indicator hS).mul hMu.lintegral_kernel_prod_right'
  have hf (sel : V) : Measurable (f sel) := by
    by_cases h : keep sel
    · simpa only [f, h, ite_true] using s.measurable_warmTransportClosedSelectionWeight
        F v r reg clearance cap visitors fill q sel
    · simp only [f, h, ite_false]
      exact measurable_const
  have hLaw (sel : V) : (if keep sel then law q sel else 0) = (ν).withDensity (f sel) := by
    by_cases h : keep sel
    · simp only [f, h, ite_true]
      rfl
    · simp [f, h]
  change (∑ sel : V, if keep sel then law q sel else 0) ≤ _
  simp_rw [hLaw]
  rw [← withDensity_finsetSum ν _ (fun sel _ ↦ hf sel),
    map_physicalFreezeBranchLaw_fst s F v r reg clearance cap visitors fill, ← withDensity_smul _ hd]
  exact withDensity_mono ((s.ae_sum_warmTransportClosedSelectionWeight_jointSelection_le F v r reg clearance cap
    visitors fill hRange hr hε hq hq₁ hScale hSmall hMean).mono fun _ hz ↦ hz J)

set_option maxHeartbeats 850000 in
/-- A pair of unfrozen arms loses at most the sum of its two single-arm
selection bounds. This measure bound also applies after restricting to any
measurable observed terminal set. -/
theorem sum_warmTransportPhysicalClosedRecordLaw_eitherSelection_le
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, z ∈ S → weight z ≠ 0 → (∏ j : R, tested z j univ) ≠ 0 →
      ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1, (∫ u, s.freezeMutualDeficit F v e
        (fun j ↦ u j.val) ∂normalized z) ≤ ε)
    (i j : R) :
    (∑ sel : V, if sel i = true ∨ sel j = true then law q sel else 0) ≤
      ENNReal.ofReal (6 * q) • prior := by
  let μ (a : R) := ∑ sel : V, if sel a = true then law q sel else 0
  have h (a : R) : μ a ≤ ENNReal.ofReal (3 * q) • prior := by
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, μ]
      using s.sum_warmTransportPhysicalClosedRecordLaw_jointSelection_le F v r reg clearance cap visitors fill
        hRange hr hε hq hq₁ hScale hSmall hMean {a}
  have hLe (sel : V) : (if sel i = true ∨ sel j = true then law q sel else 0) ≤
      (if sel i = true then law q sel else 0) + (if sel j = true then law q sel else 0) := by
    by_cases hi : sel i = true <;> by_cases hj : sel j = true <;> simp [hi, hj]
    apply Measure.le_iff.mpr
    intro A _
    rw [Measure.add_apply]
    exact le_self_add
  calc
    _ ≤ μ i + μ j := by
      dsimp only [μ]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun sel _ ↦ hLe sel)
    _ ≤ ENNReal.ofReal (3 * q) • prior + ENNReal.ofReal (3 * q) • prior := add_le_add (h i) (h j)
    _ = _ := by
      rw [← add_smul, ← ENNReal.ofReal_add (by positivity : 0 ≤ 3 * q) (by positivity : 0 ≤ 3 * q)]
      congr 2
      ring

set_option maxHeartbeats 850000 in
/-- Counting losses in an observed collection of arm pairs keeps the same
factor, even when each pair has its own observed terminal event. -/
theorem sum_warmTransportPhysicalClosedRecordLaw_terminalSelectionLoss_le
    {L : Type*} (labels : Finset L) (incoming outgoing : L → R)
    (terminal : L → Set Z) (hTerminal : ∀ i ∈ labels, MeasurableSet (terminal i))
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, z ∈ S → weight z ≠ 0 → (∏ j : R, tested z j univ) ≠ 0 →
      ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1, (∫ u, s.freezeMutualDeficit F v e
        (fun j ↦ u j.val) ∂normalized z) ≤ ε) :
    (∑ sel : V, ∑ i ∈ labels, if sel (incoming i) = true ∨ sel (outgoing i) = true then
        law q sel (terminal i) else 0) ≤ ENNReal.ofReal (6 * q) * ∑ i ∈ labels, prior (terminal i) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := (Measure.le_iff.mp (s.sum_warmTransportPhysicalClosedRecordLaw_eitherSelection_le
    F v r reg clearance cap visitors fill hRange hr hε hq hq₁ hScale hSmall hMean (incoming i) (outgoing i)))
    (terminal i) (hTerminal i hi)
  have hAt (sel : V) : (if sel (incoming i) = true ∨ sel (outgoing i) = true then law q sel else 0)
      (terminal i) = if sel (incoming i) = true ∨ sel (outgoing i) = true then law q sel (terminal i) else 0 := by
    split <;> simp_all
  simpa only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, hAt] using h

end
end BoseEinstein.OpenArmWholePeriodStitch
