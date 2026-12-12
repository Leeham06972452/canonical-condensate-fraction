import BoseEinstein.WarmTransportObservedTerminalCount
import BoseEinstein.OpenArmAugmentedCandidateLoss
import BoseEinstein.GoodSiteJointFailure

/-! Joint retained shortages on the whole-period physical selection. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private sum_selectionEvent_le from BoseEinstein.OpenArmAugmentedCandidateLoss
open private map_physicalFreezeBranchLaw_fst from BoseEinstein.WarmTransportClosedPositiveLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "R" => RemainingArm F
local notation "V" => (R → Bool)
local notation "L" => {i : s.Active // i ∉ F}
local notation "arm" => (fun (i : L) (d : Fin 2) ↦ (Subtype.mk (Subtype.val i, d) (Subtype.property i) : R))
local notation "G" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "S" => OpenArmLocalVertexFreezeGeometry.validRecords (G) Finset.univ F s.physicalFreezeEnds fill
local notation "weight" => s.physicalFreezeRecordDensity F v fill
local notation "K" => s.physicalFreezeSurvivorKernel F v r reg clearance cap visitors fill
local notation "mutual" => s.physicalFreezeMutualDensity F v
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "law" => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "density" => s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill
local notation "W" => s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill
local notation "ν" => s.warmTransportClosedSelectionReference F
local notation "prior" => Measure.map Prod.fst (s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill)
local notation "marginalDensity" => (fun z : Z ↦ Set.indicator S weight z * ∫⁻ u, mutual (z, u) ∂K z)

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 170000 in
private theorem sum_warmTransportPhysicalClosedRecordLaw_candidateLoss_le {J : Type*} [Fintype J]
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε z)
    (E : V → Set Z) (hE : ∀ sel, MeasurableSet (E sel))
    (C : Z → J → Finset R) (M : ℕ)
    (hDis : ∀ z, Pairwise fun j j' ↦ Disjoint (C z j) (C z j'))
    (hCard : ∀ z j, (C z j).card ≤ M)
    (hCover : ∀ z sel, z ∈ E sel → ∀ j, ∃ u ∈ C z j, sel u = true) :
    (∑ sel : V, law q sel (E sel)) ≤
      ENNReal.ofReal (((M : ℝ) * (3 * q)) ^ Fintype.card J) * prior univ := by
  have hInt (sel : V) : law q sel (E sel) = ∫⁻ z, (E sel).indicator (density q sel) z ∂ν := by
    change (ν).withDensity (density q sel) (E sel) = _
    rw [withDensity_apply _ (hE sel), lintegral_indicator (hE sel)]
  have hMeas (sel : V) : Measurable ((E sel).indicator (density q sel)) :=
    (s.measurable_warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel).indicator (hE sel)
  simp_rw [hInt]
  rw [← lintegral_finsetSum _ (fun sel _ ↦ hMeas sel),
    map_physicalFreezeBranchLaw_fst s F v r reg clearance cap visitors fill,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hMean] with z hZ
  let f (sel : V) := (E sel).indicator (density q sel) z
  change (∑ sel : V, f sel) ≤ _
  let base := (S).indicator weight z * ∏ j : R, tested z j univ
  have hFactor (sel : V) : f sel = base * ENNReal.ofReal (if z ∈ E sel then W z q sel else 0) := by
    by_cases h : z ∈ E sel <;>
      simp [f, h, base, warmTransportClosedSelectionWeight, indicator_of_mem, indicator_of_notMem]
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
    exact hBase (by rw [show base = (S).indicator weight z * ∏ j : R, tested z j univ from rfl, h, mul_zero])
  obtain ⟨hIntegral, hPositive, hInclusion⟩ := s.physicalFreezePositiveExpansion
    F v r reg clearance cap visitors fill hRange hr z hε hq hq₁ hScale hSmall (hZ hValid hWeight hTest)
  have hMarginal : marginalDensity z = base * ∑ sel : V, ENNReal.ofReal (W z q sel) := by
    dsimp only [base]
    rw [hIntegral, ← mul_assoc]
  have hPositiveSum : 0 < ∑ sel : V, W z q sel :=
    Finset.sum_pos (fun sel _ ↦ hPositive sel) Finset.univ_nonempty
  have hLoss := sum_selectionEvent_le (W z q) (fun sel ↦ (hPositive sel).le)
    (fun sel ↦ z ∈ E sel) (C z) (hDis z) M (hCard z) (show 0 ≤ 3 * q by positivity)
    (hCover z) (fun A ↦ (div_le_iff₀ hPositiveSum).mp (hInclusion A))
  dsimp only at hMarginal
  rw [← ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ ite_nonneg (hPositive sel).le le_rfl), hMarginal]
  calc
    _ ≤ base * ENNReal.ofReal (((M : ℝ) * (3 * q)) ^ Fintype.card J * (∑ sel : V, W z q sel)) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hLoss)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((M : ℝ) * (3 * q)) ^ Fintype.card J),
        ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ (hPositive sel).le)]
      ac_rfl

local notation "X" => Torus b.side
local notation "hit" => s.warmTransportClosedTerminalEvent F r
local notation "obs" => s.warmTransportObservedTerminalCount F r

private def warmTransportTerminalCandidates (home : Set X) (z : Z) : Finset L :=
  Finset.univ.filter fun i ↦ z ∈ hit home univ i

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
private theorem warmTransportObservedTerminalCount_eq_card (sel : V) (home : Set X) (z : Z) :
    obs sel home univ z = (((s.warmTransportTerminalCandidates F r home z).filter
      (fun i ↦ sel (arm i 0) = false ∧ sel (arm i 1) = false)).card : ℝ≥0∞) := by
  classical
  unfold warmTransportObservedTerminalCount warmTransportTerminalCandidates
  rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : z ∈ hit home univ i
  · by_cases h₀ : sel (arm i 0) = true <;> by_cases h₁ : sel (arm i 1) = true <;>
      simp_all [indicator_of_mem]
  · simp only [hi, false_and, ite_false, Nat.cast_zero, indicator_of_notMem hi]
    split <;> rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Joint shortages among sites with enough compact candidates cost one
factor of `6 * q * quota` per site under the physical closed selection. -/
theorem sum_warmTransportPhysicalClosedRecordLaw_quotaLoss_le {J : Type*} [Fintype J]
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε z)
    (home : J → Set X) (hHome : ∀ j, MeasurableSet (home j))
    (hDis : Pairwise fun j j' ↦ Disjoint (home j) (home j'))
    (quota : ℕ) :
    (∑ sel : V, law q sel {z | ∀ j,
        (quota : ℝ≥0∞) ≤ obs (fun _ ↦ false) (home j) univ z ∧
          obs sel (home j) univ z < (quota : ℝ≥0∞)}) ≤
      (ENNReal.ofReal (6 * (quota : ℝ) * q)) ^ Fintype.card J * prior univ := by
  classical
  let E (sel : V) : Set Z := {z | ∀ j, (quota : ℝ≥0∞) ≤ obs (fun _ ↦ false) (home j) univ z ∧
    obs sel (home j) univ z < (quota : ℝ≥0∞)}
  have hE (sel : V) : MeasurableSet (E sel) := by
    simp only [E, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact (measurableSet_le measurable_const (s.measurable_warmTransportObservedTerminalCount
      F r (fun _ ↦ false) (hHome j) MeasurableSet.univ)).inter
        (measurableSet_lt (s.measurable_warmTransportObservedTerminalCount F r sel (hHome j)
          MeasurableSet.univ) measurable_const)
  let full (z : Z) (j : J) := s.warmTransportTerminalCandidates F r (home j) z
  let short (z : Z) (j : J) := if h : quota ≤ (full z j).card then
    (Finset.exists_subset_card_eq h).choose else ∅
  have hShort (z : Z) (j : J) (h : quota ≤ (full z j).card) :
      short z j ⊆ full z j ∧ (short z j).card = quota := by
    simpa only [short, dite_eq_left h] using (Finset.exists_subset_card_eq h).choose_spec
  have hSub (z : Z) (j : J) : short z j ⊆ full z j := by
    by_cases h : quota ≤ (full z j).card
    · exact (hShort z j h).1
    · simp [short, h]
  let pair (a : R) : L := ⟨a.val.1, a.property⟩
  let encode : R ↪ L × Fin 2 := ⟨fun a ↦ (pair a, a.val.2), fun a a' h ↦
    Subtype.ext (Prod.ext (congrArg (fun p : L × Fin 2 ↦ p.1.val) h)
      (congrArg (fun p : L × Fin 2 ↦ p.2) h))⟩
  let C (z : Z) (j : J) := deletionCandidateArms pair (short z j)
  have hDisC (z : Z) : Pairwise fun j j' ↦ Disjoint (C z j) (C z j') := by
    intro j j' hne
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have hj := hSub z j (Finset.mem_filter.mp ha).2
    have hj' := hSub z j' (Finset.mem_filter.mp ha').2
    exact Set.disjoint_left.mp (hDis hne) (Finset.mem_filter.mp hj).2.2.1 (Finset.mem_filter.mp hj').2.2.1
  have hCard (z : Z) (j : J) : (C z j).card ≤ quota * 2 := by
    have hBound := card_deletionCandidateArms_le pair encode (fun _ ↦ rfl) (short z j)
    refine hBound.trans (Nat.mul_le_mul_right 2 ?_)
    by_cases h : quota ≤ (full z j).card
    · exact (hShort z j h).2.le
    · simp [short, h]
  have hCover (z : Z) (sel : V) (hz : z ∈ E sel) (j : J) : ∃ a ∈ C z j, sel a = true := by
    obtain ⟨hEnough, hBad⟩ := hz j
    have hEnough' : quota ≤ (full z j).card := by
      rw [s.warmTransportObservedTerminalCount_eq_card F r] at hEnough
      simpa [full] using hEnough
    by_contra! hNone
    have hKept : short z j ⊆ (full z j).filter (fun i ↦ sel (arm i 0) = false ∧ sel (arm i 1) = false) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨hSub z j hi, ?_, ?_⟩
      · exact Bool.eq_false_iff.mpr (hNone (arm i 0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      · exact Bool.eq_false_iff.mpr (hNone (arm i 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    rw [s.warmTransportObservedTerminalCount_eq_card F r] at hBad
    exact (not_le_of_gt hBad) (by exact_mod_cast (hShort z j hEnough').2 ▸ Finset.card_le_card hKept)
  have hLoss := s.sum_warmTransportPhysicalClosedRecordLaw_candidateLoss_le F v r reg clearance cap visitors fill
    hRange hr hε hq hq₁ hScale hSmall hMean E hE C (quota * 2) hDisC hCard hCover
  convert hLoss using 2
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 6 * (quota : ℝ) * q)]
  congr 2
  push_cast
  ring

end
end BoseEinstein.OpenArmWholePeriodStitch
