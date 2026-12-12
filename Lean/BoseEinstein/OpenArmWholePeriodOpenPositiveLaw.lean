import BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion
import BoseEinstein.OpenArmWholePeriodOpenTaggedRemainder

/-! The measured positive selection law of the actual reopened whole-period branch. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators Classical

open private openRootFrozenReference_eq_removed from BoseEinstein.OpenArmWholePeriodOpenTaggedRemainder
open private openRootBathReference from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (v : Interaction) (x y : Torus b.side) (r reg clearance : ℝ)
variable (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "R" => RemainingArm t.frozen
local notation "A" => s.FreezeArm
local notation "U" => R → A
local notation "V" => R → Bool
local notation "Geom" => s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "valid" => OpenArmLocalVertexFreezeGeometry.validRecords Geom Finset.univ t.frozen ends fill
local notation "recordDensity" => s.openRootFreezeRecordDensity t.root v x y t.frozen fill
local notation "recordPrior" => s.rootRemovedFreezeRecordMeasure t.frozen t.root
local notation "tested" => s.openRootTestedArmKernel t.root v x y r reg clearance cap visitors t.frozen fill
local notation "survivor" => s.openRootFreezeSurvivorKernel t.root v x y r reg clearance cap visitors t.frozen fill
local notation "mutual" => s.openRootFreezeMutualDensity t.root v x t.frozen
local notation "branch" => s.openRootFreezeBranchLaw t.root v x y r reg clearance cap visitors t.frozen fill
local notation "normalized" => s.openRootNormalizedProductKernel t.root v x y r reg clearance cap visitors t.frozen fill
local notation "selection" => s.openRootSelectionWeight t.root v x y r reg clearance cap visitors t.frozen fill
local notation "edges" => s.openRootObservedCutoff t.root x r cap t.frozen

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
private theorem measurableSet_openRootValid : MeasurableSet valid :=
  (Geom).measurableSet_recordedSectionValid Finset.univ t.frozen ends
    (s.measurable_openRootPhysicalFreezeEnds t.root x y) fill

/-- The actual frozen record mass, including every tested survivor's
unnormalized individual contribution. -/
def openRootPositiveFrozenBase (z : Z) : ℝ≥0∞ :=
  Set.indicator valid recordDensity z * ∏ j : R, tested j z univ

local notation "base" => s.openRootPositiveFrozenBase t v x y r reg clearance cap visitors fill

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem measurable_openRootPositiveFrozenBase : Measurable base :=
  ((s.measurable_openRootFreezeRecordDensity t.root v x y t.frozen fill).indicator
    (s.measurableSet_openRootValid t x y r reg clearance cap visitors fill)).mul
    (Finset.measurable_prod _ fun j _ ↦ Kernel.measurable_coe (tested j) MeasurableSet.univ)

set_option synthInstance.maxHeartbeats 150000 in
omit [DiscreteMeasurableSpace s.Arm] in
/-- Integrating the tested lifted paths gives the exact marginal on the
common exterior and frozen-arm reference. -/
theorem map_openRootFreezeBranchLaw_fst : (branch).map Prod.fst = (recordPrior).withDensity
    (fun z ↦ Set.indicator valid recordDensity z * ∫⁻ a, mutual (z, a) ∂survivor z) := by
  let μ := recordPrior
  let h := Set.indicator valid recordDensity
  let K := survivor
  let J := mutual
  have hValid := s.measurableSet_openRootValid t x y r reg clearance cap visitors fill
  have hh : Measurable h := (s.measurable_openRootFreezeRecordDensity t.root v x y t.frozen fill).indicator hValid
  have hJ : Measurable J := s.measurable_openRootFreezeMutualDensity t.root v x t.frozen
  have hI : Measurable (fun z : Z ↦ ∫⁻ a, J (z, a) ∂K z) := hJ.lintegral_kernel_prod_right'
  have hLaw : branch = ((μ.withDensity h) ⊗ₘ K).withDensity J := by
    change ((((openRootBathReference s t.root x ⊗ₘ openArmProductKernel
      (fun j : FrozenArm t.frozen ↦ s.openRootFreezeArmKernel t.root x y j.val)).restrict valid
      ).withDensity recordDensity) ⊗ₘ K).withDensity J = _
    rw [openRootFrozenReference_eq_removed s t x y, withDensity_indicator hValid]
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure recordPrior)
  have : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
  have : SFinite (μ.withDensity h) := Measure.withDensity.instSFinite
  rw [hLaw]
  ext E hE
  have hPre : Prod.fst ⁻¹' E = E ×ˢ (univ : Set U) := by ext p; simp
  rw [Measure.map_apply measurable_fst hE, hPre, withDensity_apply _ (hE.prod MeasurableSet.univ),
    Measure.setLIntegral_compProd hJ hE MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hh hI hE, withDensity_apply _ hE]
  rfl

/-- A weighted positive summand on the common frozen prior. -/
def openRootPositiveBranchWeight (q : ℝ) (sel : V) (z : Z) : ℝ≥0∞ :=
  base z * ENNReal.ofReal (selection z q sel)

local notation "weight" => s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem measurable_openRootPositiveBranchWeight (q : ℝ) (sel : V) : Measurable (weight q sel) :=
  (s.measurable_openRootPositiveFrozenBase t v x y r reg clearance cap visitors fill).mul
    (s.measurable_openRootSelectionWeight t.root v x y r reg clearance cap visitors t.frozen fill q sel).ennreal_ofReal

/-- The positive expansion retains the selection on a discrete coordinate. -/
def openRootPositiveBranchLaw (q : ℝ) : Measure (V × Z) :=
  ∑ sel : V, ((recordPrior).withDensity (weight q sel)).map (fun z ↦ (sel, z))

local notation "positiveLaw" => s.openRootPositiveBranchLaw t v x y r reg clearance cap visitors fill

omit [DiscreteMeasurableSpace s.Arm] in
theorem map_restrict_openRootPositiveBranchLaw_snd (q : ℝ) (keep : V → Prop) [DecidablePred keep] :
    ((positiveLaw q).restrict {p | keep p.1}).map Prod.snd =
      (recordPrior).withDensity (fun z ↦ ∑ sel : V, if keep sel then weight q sel z else 0) := by
  let f (sel : V) (z : Z) := if keep sel then weight q sel z else 0
  let B : Set (V × Z) := {p | keep p.1}
  have hB : MeasurableSet B := measurable_fst ((to_countable {sel | keep sel}).measurableSet)
  have hf (sel : V) : Measurable (f sel) := by
    by_cases hs : keep sel <;> simp only [f, hs, ite_true, ite_false]
    · exact s.measurable_openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q sel
    · exact measurable_const
  have hSum : (recordPrior).withDensity (fun z ↦ ∑ sel : V, f sel z) = ∑ sel : V, (recordPrior).withDensity (f sel) := by
    rw [← Measure.sum_fintype, ← withDensity_tsum hf]
    simp only [tsum_fintype]
    congr 1
    funext z
    simp only [Finset.sum_apply]
  change ((positiveLaw q).restrict B).map Prod.snd = (recordPrior).withDensity (fun z ↦ ∑ sel, f sel z)
  rw [hSum]
  ext E hE
  rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE)]
  unfold openRootPositiveBranchLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro sel _
  have hsel : Measurable (fun z : Z ↦ (sel, z)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hsel ((measurable_snd hE).inter hB)]
  by_cases hs : keep sel
  · have hPre : (fun z : Z ↦ (sel, z)) ⁻¹' (Prod.snd ⁻¹' E ∩ B) = E := by ext z; simp [B, hs]
    rw [hPre]
    simp only [f, hs, ite_true]
  · have hPre : (fun z : Z ↦ (sel, z)) ⁻¹' (Prod.snd ⁻¹' E ∩ B) = ∅ := by ext z; simp [B, hs]
    rw [hPre]
    simp [f, hs]

/-- The normalized edge mean only needs to be small on records with a
nonzero physical base. -/
def OpenRootSupportedMeanBound (ε : ℝ) : Prop :=
  ∀ᵐ z ∂recordPrior, base z ≠ 0 → ∀ e ∈ edges z,
    (∫ a, s.freezeMutualDeficit t.frozen v e (fun j ↦ a j.val) ∂normalized z) ≤ ε

set_option maxHeartbeats 1600000 in
/-- Forgetting the Bernoulli selection yields exactly the actual physical
frozen marginal. On that same marginal jointly recording prescribed arms
has mass at most `(3*q)^|J|`. -/
theorem map_openRootPositiveBranchLaw_snd_and_selection_bound (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : s.OpenRootSupportedMeanBound t v x y r reg clearance cap visitors fill ε) :
    (positiveLaw q).map Prod.snd = (branch).map Prod.fst ∧
      ∀ J : Finset R, ((positiveLaw q).restrict {p | ∀ j ∈ J, p.1 j = true}).map Prod.snd ≤
        ENNReal.ofReal ((3 * q) ^ J.card) • (branch).map Prod.fst := by
  let h := Set.indicator valid recordDensity
  let d (z : Z) := h z * ∫⁻ a, mutual (z, a) ∂survivor z
  have hh : Measurable h := (s.measurable_openRootFreezeRecordDensity t.root v x y t.frozen fill).indicator
    (s.measurableSet_openRootValid t x y r reg clearance cap visitors fill)
  have hd : Measurable d := hh.mul (s.measurable_openRootFreezeMutualDensity t.root v x t.frozen).lintegral_kernel_prod_right'
  have hDiag : ∀ᵐ z ∂recordPrior, (∑ sel : V, weight q sel z) = d z ∧
      ∀ J : Finset R, (∑ sel : V, if ∀ j ∈ J, sel j = true then weight q sel z else 0) ≤
        ENNReal.ofReal ((3 * q) ^ J.card) * d z := by
    filter_upwards [hMean] with z hMeanZ
    by_cases hz : base z = 0
    · have hz' : h z * ∏ j : R, tested j z univ = 0 := hz
      have hdZ : d z = 0 := by
        rw [show d z = h z * ∫⁻ a, mutual (z, a) ∂survivor z from rfl,
          s.openRootFreezeSurvivorKernel_eq_smul_normalized t.root v x y r reg clearance cap visitors t.frozen fill z,
          lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hz', zero_mul]
      simp [openRootPositiveBranchWeight, hz, hdZ]
    · obtain ⟨hInt, hPos, hBound⟩ := s.openRootFreezePositiveExpansion t.root v x y r reg clearance cap visitors t.frozen fill
        hRange hr z hε hq hq₁ hScale hqSmall (hMeanZ hz)
      have hdZ : d z = base z * ∑ sel : V, ENNReal.ofReal (selection z q sel) := by
        change h z * (∫⁻ a, mutual (z, a) ∂survivor z) = _
        rw [hInt, ← mul_assoc]
        rfl
      constructor
      · rw [hdZ, Finset.mul_sum]
        rfl
      · intro J
        let keep (sel : V) := ∀ j ∈ J, sel j = true
        have hPosSum : 0 < ∑ sel : V, selection z q sel := Finset.sum_pos (fun sel _ ↦ hPos sel) Finset.univ_nonempty
        have h := (div_le_iff₀ hPosSum).mp (hBound J)
        have hTerm (sel : V) : (if keep sel then weight q sel z else 0) =
            base z * ENNReal.ofReal (if keep sel then selection z q sel else 0) := by
          by_cases hs : keep sel <;> simp [hs, openRootPositiveBranchWeight]
        change (∑ sel : V, if keep sel then weight q sel z else 0) ≤ _
        simp_rw [hTerm]
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ ite_nonneg (hPos sel).le le_rfl), hdZ]
        calc
          _ ≤ base z * ENNReal.ofReal ((3 * q) ^ J.card * ∑ sel : V, selection z q sel) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h)
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3 * q) ^ J.card),
              ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ (hPos sel).le)]
            ac_rfl
  rw [s.map_openRootFreezeBranchLaw_fst t v x y r reg clearance cap visitors fill]
  constructor
  · have hMap := s.map_restrict_openRootPositiveBranchLaw_snd t v x y r reg clearance cap visitors fill q (fun _ ↦ True)
    change ((positiveLaw q).restrict univ).map Prod.snd = _ at hMap
    simp only [Measure.restrict_univ, ite_true] at hMap
    rw [hMap]
    exact withDensity_congr_ae (hDiag.mono fun _ h ↦ h.1)
  · intro J
    rw [s.map_restrict_openRootPositiveBranchLaw_snd t v x y r reg clearance cap visitors fill q
      (fun sel ↦ ∀ j ∈ J, sel j = true), ← withDensity_smul _ hd]
    exact withDensity_mono (hDiag.mono fun _ h ↦ h.2 J)

end
end BoseEinstein.OpenArmWholePeriodStitch
