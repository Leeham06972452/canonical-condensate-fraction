import BoseEinstein.OpenArmWholePeriodCutoffLaw
import BoseEinstein.OpenArmConditionalPositive

/-! # Positive selection of the physically tested whole-period arms -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exterior] [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "A" => s.FreezeArm
local notation "U" => RemainingArm F → A
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "survivor" => s.physicalFreezeSurvivorKernel F v r reg clearance cap visitors fill

/-- Normalize one tested lifted arm. The pin law at a zero-mass fibre
is immaterial when recovering the physical law. -/
def physicalFreezeNormalizedArm (z : Z) (j : RemainingArm F) : Measure A :=
  if tested z j univ = 0 then s.liftedFreezeArmKernel j.val z.1 else (tested z j univ)⁻¹ • tested z j

local notation "normArm" => s.physicalFreezeNormalizedArm F v r reg clearance cap visitors fill

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
instance (z : Z) (j : RemainingArm F) : IsProbabilityMeasure (normArm z j) := by
  constructor
  by_cases h₀ : tested z j univ = 0
  · rw [physicalFreezeNormalizedArm, ite_eq_left h₀, measure_univ]
  · rw [physicalFreezeNormalizedArm, ite_eq_right h₀, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel h₀ (measure_ne_top _ _)]

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem physicalFreezeNormalizedArm_smul (z : Z) (j : RemainingArm F) :
    (tested z j univ) • normArm z j = tested z j := by
  by_cases h₀ : tested z j univ = 0
  · rw [h₀, zero_smul]
    exact (Measure.measure_univ_eq_zero.mp h₀).symm
  · rw [physicalFreezeNormalizedArm, ite_eq_right h₀, smul_smul,
      ENNReal.mul_inv_cancel h₀ (measure_ne_top _ _), one_smul]

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem physicalFreezeNormalizedArm_le_two_smul (z : Z) (j : RemainingArm F)
    (hHalf : (2 : ℝ≥0∞)⁻¹ ≤ tested z j univ) : normArm z j ≤ (2 : ℝ≥0∞) • s.liftedFreezeArmKernel j.val z.1 := by
  have h₀ : tested z j univ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 2⁻¹) hHalf)
  have hInv : (tested z j univ)⁻¹ ≤ 2 := by simpa only [inv_inv] using (ENNReal.inv_le_inv.mpr hHalf)
  rw [physicalFreezeNormalizedArm, ite_eq_right h₀]
  intro T
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hInv ((s.physicalFreezeTestedArmMeasure_le F v r reg clearance cap visitors fill z j) T)

def physicalFreezeNormalizedProduct (z : Z) : Measure U := Measure.pi (normArm z)

local notation "normalized" => s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill

instance (z : Z) : IsProbabilityMeasure (normalized z) := by
  unfold physicalFreezeNormalizedProduct
  infer_instance

theorem physicalFreezeSurvivorKernel_eq_smul_normalized (z : Z) :
    survivor z = (∏ j, tested z j univ) • normalized z := by
  have (j : RemainingArm F) : SigmaFinite (tested z j) := IsFiniteMeasure.toSigmaFinite _
  have (j : RemainingArm F) : SigmaFinite (normArm z j) := IsFiniteMeasure.toSigmaFinite _
  rw [s.physicalFreezeSurvivorKernel_apply]
  apply Measure.pi_eq
  intro t _
  rw [Measure.smul_apply, smul_eq_mul, physicalFreezeNormalizedProduct, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun μ : Measure A ↦ μ (t j)) (s.physicalFreezeNormalizedArm_smul F v r reg clearance cap visitors fill z j)

def physicalFreezeSelectionWeight (z : Z) (q : ℝ) (sel : RemainingArm F → Bool) : ℝ :=
  cuttingLabelProbability (fun _ ↦ q) sel *
    armInteractionExpansion (s.freezeCutoffEdges F r cap z.1.1) (openArmSupport Sym2.toFinset) q
      (fun H ↦ ∫ u, ∏ e ∈ H, s.freezeMutualDeficit F v e (fun j ↦ u j.val) ∂normalized z) sel

set_option maxHeartbeats 1100000 in
/-- At the actual frozen whole-period record, the mutual integral is the
positive Bernoulli sum times the product of actual individual masses.
The retained-edge mean is the exact quantitative premise. -/
theorem physicalFreezePositiveExpansion (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    (z : Z) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1,
      (∫ a, s.freezeMutualDeficit F v e (fun j ↦ a j.val) ∂normalized z) ≤ ε) :
    let W := s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill z q
    (∫⁻ a, s.physicalFreezeMutualDensity F v (z, a) ∂survivor z) =
      (∏ j, tested z j univ) * ∑ sel : RemainingArm F → Bool, ENNReal.ofReal (W sel) ∧
    (∀ sel, 0 < W sel) ∧
    ∀ R : Finset (RemainingArm F),
      (∑ sel : RemainingArm F → Bool, if ∀ j ∈ R, sel j = true then W sel else 0) /
        (∑ sel, W sel) ≤ (3 * q) ^ R.card := by
  intro W
  let edges := s.freezeCutoffEdges F r cap z.1.1
  let deficit := s.freezeMutualDeficit F v
  let m := normalized z
  let g (a : U) : ℝ := ∏ e ∈ edges, (1 - deficit e (fun j ↦ a j.val))
  have : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (normalized z))
  have hInd : iIndepFun (fun (j : RemainingArm F) (a : U) ↦ a j) m :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hD₀ (e : s.MutualEdge F) (a : U) : 0 ≤ deficit e (fun j ↦ a j.val) :=
    (s.freezeMutualDeficit_mem_Icc F v e _).1
  have hD₁ (e : s.MutualEdge F) (a : U) : deficit e (fun j ↦ a j.val) ≤ 1 :=
    (s.freezeMutualDeficit_mem_Icc F v e _).2
  have h := openArmInteractionExpansion_positive_and_joint_inclusion («A» := fun _ : RemainingArm F ↦ s.FreezeArm)
    Sym2.toFinset edges
    (s.freezeCutoffEdges_ends_card F r cap z.1.1) cap (s.freezeCutoffEdges_degree_le F r hr cap z.1.1)
    deficit (s.measurable_freezeMutualDeficit F v) (fun (j : RemainingArm F) (a : U) ↦ a j)
    (fun j ↦ measurable_pi_apply j) hInd hD₀ hD₁ hε hq hq₁ hScale hqSmall hMean
  obtain ⟨hSum, hPos, hInclusion⟩ := h
  have hWPos (sel : RemainingArm F → Bool) : 0 < W sel := by
    apply mul_pos _ (hPos sel)
    exact Finset.prod_pos fun j _ ↦ by split <;> linarith
  have hSum' : (∑ sel, W sel) = ∫ a, g a ∂m := hSum
  have hg : Measurable g := Finset.measurable_prod _ fun e _ ↦ measurable_const.sub
    ((s.measurable_freezeMutualDeficit F v e).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val))
  have hg₀ (a : U) : 0 ≤ g a := Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hD₁ e a)
  have hg₁ (a : U) : g a ≤ 1 :=
    Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (hD₁ e a)) (fun e _ ↦ sub_le_self _ (hD₀ e a))
  have hgInt : Integrable g m := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_of_nonneg (hg₀ a)]; exact hg₁ a)
  have hIntegral : (∫⁻ a, ENNReal.ofReal (g a) ∂m) = ∑ sel, ENNReal.ofReal (W sel) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgInt (Filter.Eventually.of_forall hg₀), ← hSum',
      ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ (hWPos sel).le)]
  refine ⟨?_, hWPos, hInclusion⟩
  calc
    _ = ∫⁻ a, ∏ e ∈ edges, ENNReal.ofReal (1 - deficit e (fun j ↦ a j.val)) ∂survivor z :=
      lintegral_congr_ae (s.physicalFreezeMutualDensity_eq_cutoff_ae F v r reg clearance cap visitors fill hRange z)
    _ = ∫⁻ a, ENNReal.ofReal (g a) ∂survivor z := by
      apply lintegral_congr
      intro a
      exact (ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ sub_nonneg.mpr (hD₁ e a))).symm
    _ = _ := by
      rw [s.physicalFreezeSurvivorKernel_eq_smul_normalized, lintegral_smul_measure, smul_eq_mul, hIntegral]

end
end BoseEinstein.OpenArmWholePeriodStitch
