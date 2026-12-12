import BoseEinstein.OpenArmBridgeContact

/-!
# Frozen-path loss of an individual arm kernel

The finite mesh controls the loss of the free bridge mass against a
frozen bath. The same bound applies to the hard exclusion indicator and
to any nonnegative potential supported within the contact range.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

variable {F J E Ω : Type*}

/-- A unit weight on the safe event loses at most the probability of the
failure event, with no measurability requirement on the weight itself. -/
theorem openArm_weightAverage_bounds [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good samples : Set Ω) (hGood : MeasurableSet good) (hSamples : MeasurableSet samples)
    (w : Ω → ℝ≥0∞) (hw : ∀ ω, w ω ≤ 1) (hSafe : ∀ ω ∈ good \ samples, w ω = 1) :
    1 - (μ goodᶜ + μ samples) ≤ ∫⁻ ω, w ω ∂μ ∧ (∫⁻ ω, w ω ∂μ) ≤ 1 := by
  have hLower : μ (good \ samples) ≤ ∫⁻ ω, w ω ∂μ := by
    have hIndicator := lintegral_indicator_const (μ := μ) (hGood.diff hSamples) (1 : ℝ≥0∞)
    rw [one_mul] at hIndicator
    rw [← hIndicator]
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ good \ samples
    · rw [indicator_of_mem hω, hSafe ω hω]
    · rw [indicator_of_notMem hω]
      exact bot_le
  constructor
  · apply tsub_le_iff_right.mpr
    have hUniv : (good \ samples) ∪ (goodᶜ ∪ samples) = univ := by
      ext ω
      simp only [mem_union, mem_sdiff, mem_compl_iff, mem_univ, iff_true]
      tauto
    calc
      1 = μ ((good \ samples) ∪ (goodᶜ ∪ samples)) := by rw [hUniv, measure_univ]
      _ ≤ μ (good \ samples) + μ (goodᶜ ∪ samples) := measure_union_le _ _
      _ ≤ (∫⁻ ω, w ω ∂μ) + (μ goodᶜ + μ samples) :=
        add_le_add hLower (measure_union_le _ _)
  · simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono (μ := μ) hw

theorem OpenArmBathMesh.measurableSet_bridge_samples (m : OpenArmBathMesh F J)
    [Fintype J] (t : ℝ) (a x : Point) (frozen : F → Time → Point) (r : ℝ) :
    MeasurableSet (⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen r j) := by
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_le ((leg_eval_measurable t a x (m.armTime j)).dist measurable_const)
    measurable_const

/-- The normalized frozen-bath bridge weight has a lower bound of one
minus the quality loss and the mesh bound, and an upper bound of one. -/
theorem OpenArmBathMesh.bridgeAverage_bounds [Fintype J] (m : OpenArmBathMesh F J)
    (t : ℝ) (a x : Point) (frozen : F → Time → Point)
    (good : Set OAI.HardSphere.Bridge.Noise)
    (hGood : MeasurableSet good) {varianceFloor range sampleRadius : ℝ}
    (hFloor : 0 < varianceFloor) (hVar : ∀ j, varianceFloor ≤ (legVariance t (m.armTime j) : ℝ))
    (hr : 0 ≤ sampleRadius)
    (hMesh : good ∩ m.contacts (fun β s ↦ leg t a x β s) frozen range ⊆
      ⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen sampleRadius j)
    (w : OAI.HardSphere.Bridge.Noise → ℝ≥0∞) (hw : ∀ β, w β ≤ 1)
    (hUnit : ∀ β ∈ good, β ∉ m.contacts (fun β s ↦ leg t a x β s) frozen range → w β = 1) :
    let μ := OAI.HardSphere.Bridge.law
    1 - (μ goodᶜ + (Fintype.card J : ℝ≥0∞) *
      ENNReal.ofReal ((2 * sampleRadius * (Real.sqrt (2 * Real.pi * varianceFloor))⁻¹) ^ 3)) ≤
        ∫⁻ β, w β ∂μ ∧ (∫⁻ β, w β ∂μ) ≤ 1 := by
  let S := ⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen sampleRadius j
  have hSafe : ∀ β ∈ good \ S, w β = 1 :=
    fun β hβ ↦ hUnit β hβ.1 (fun hContact ↦ hβ.2 (hMesh ⟨hβ.1, hContact⟩))
  have hSamples := m.measurableSet_bridge_samples t a x frozen sampleRadius
  have hW := openArm_weightAverage_bounds OAI.HardSphere.Bridge.law good S hGood hSamples w hw hSafe
  refine ⟨?_, hW.2⟩
  exact (tsub_le_tsub_left (add_le_add le_rfl (m.measure_samples_le t a x frozen hFloor hVar hr)) _).trans hW.1

variable [PseudoMetricSpace E]

/-- The hard-core arm retains exactly the accepted paths with no
contact against the frozen bath. -/
def OpenArmBathMesh.hardWeight (m : OpenArmBathMesh F J)
    (arm : Ω → Time → E) (frozen : F → Time → E) (good : Set Ω) (range : ℝ) : Ω → ℝ≥0∞ :=
  (good \ m.contacts arm frozen range).indicator fun _ ↦ 1

theorem OpenArmBathMesh.hardWeight_le_one (m : OpenArmBathMesh F J)
    (arm : Ω → Time → E) (frozen : F → Time → E) (good : Set Ω) (range : ℝ) (ω : Ω) :
    m.hardWeight arm frozen good range ω ≤ 1 :=
  indicator_le_self' (fun _ _ ↦ bot_le) ω

theorem OpenArmBathMesh.hardWeight_eq_one (m : OpenArmBathMesh F J)
    (arm : Ω → Time → E) (frozen : F → Time → E) (good : Set Ω) (range : ℝ)
    (ω : Ω) (hGood : ω ∈ good) (hAvoid : ω ∉ m.contacts arm frozen range) :
    m.hardWeight arm frozen good range ω = 1 :=
  indicator_of_mem (show ω ∈ good \ m.contacts arm frozen range from ⟨hGood, hAvoid⟩) _

/-- Integrate each nonnegative pair potential over its overlap clock.
The law on pairs of times includes the arm's physical duration. -/
def openArmBathSoftWeight [Fintype F] (phaseLaw : F → Measure (Time × Time))
    (V : E → E → ℝ) (arm : Ω → Time → E) (frozen : F → Time → E) (good : Set Ω) : Ω → ℝ≥0∞ :=
  good.indicator fun ω ↦ ENNReal.ofReal (Real.exp
    (-(∑ i, ∫ p, V (arm ω p.1) (frozen i p.2) ∂phaseLaw i)))

omit [PseudoMetricSpace E] in
theorem openArmBathSoftWeight_le_one [Fintype F] (phaseLaw : F → Measure (Time × Time))
    (V : E → E → ℝ) (hV : ∀ y z, 0 ≤ V y z) (arm : Ω → Time → E) (frozen : F → Time → E)
    (good : Set Ω) (ω : Ω) : openArmBathSoftWeight phaseLaw V arm frozen good ω ≤ 1 := by
  unfold openArmBathSoftWeight
  by_cases hω : ω ∈ good
  · rw [indicator_of_mem hω, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ hV _ _)))
  · rw [indicator_of_notMem hω]
    exact bot_le

theorem OpenArmBathMesh.softWeight_eq_one [Fintype F] (m : OpenArmBathMesh F J)
    (phaseLaw : F → Measure (Time × Time))
    (hPhase : ∀ i, ∀ᵐ p ∂phaseLaw i, m.overlap i p.1 p.2)
    (V : E → E → ℝ) (range : ℝ) (hV : ∀ y z, range < dist y z → V y z = 0)
    (arm : Ω → Time → E) (frozen : F → Time → E) (good : Set Ω)
    (ω : Ω) (hGood : ω ∈ good) (hAvoid : ω ∉ m.contacts arm frozen range) :
    openArmBathSoftWeight phaseLaw V arm frozen good ω = 1 := by
  have hAction (i : F) : (∫ p, V (arm ω p.1) (frozen i p.2) ∂phaseLaw i) = 0 := by
    calc
      _ = ∫ _ : Time × Time, (0 : ℝ) ∂phaseLaw i := by
        apply integral_congr_ae
        filter_upwards [hPhase i] with p hp
        exact hV _ _ (lt_of_not_ge fun h ↦ hAvoid ⟨i, p.1, p.2, hp, h⟩)
      _ = 0 := integral_zero _ _
  simp [openArmBathSoftWeight, hGood, hAction]

end
end BoseEinstein
