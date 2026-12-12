import BoseEinstein.WarmTransportSelectedExteriorLaw

/-! # The observed warm terminal count under the selected physical law -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The eligible marks in the terminal region, read from the exposed record. -/
def warmTransportEligibleTerminalCount (U : Set (Torus b.side)) (z : s.LiftedExterior) : ℝ≥0∞ :=
  ∑ i : s.Active, U.indicator 1 (s.physicalFreezeEnds z i 0)

theorem measurable_warmTransportEligibleTerminalCount {U : Set (Torus b.side)} (hU : MeasurableSet U) :
    Measurable (s.warmTransportEligibleTerminalCount U) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (measurable_const.indicator hU).comp
    ((measurable_pi_apply (0 : Fin 2)).comp ((measurable_pi_apply i).comp s.measurable_physicalFreezeEnds))

variable (F : Finset s.Active) (r : ℝ)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "R" => RemainingArm F
local notation "I" => {i : s.Active // i ∉ F}
local notation "arm" => fun (i : I) (d : Fin 2) ↦ (Subtype.mk (Subtype.val i, d) (Subtype.property i) : R)
local notation "lost" => fun (sel : R → Bool) (i : I) ↦ sel (arm i 0) = true ∨ sel (arm i 1) = true
local notation "hit" => s.warmTransportClosedTerminalEvent F r

/-- Count the retained terminal pairs at their actual positions on one
closed selected branch. -/
def warmTransportObservedTerminalCount (sel : R → Bool) (home U : Set (Torus b.side)) (z : Z) : ℝ≥0∞ :=
  ∑ i : I, if lost sel i then 0 else (hit home U i).indicator 1 z

private theorem measurable_observedTerminalSummand
    (sel : R → Bool) {home U : Set (Torus b.side)} (hHome : MeasurableSet home) (hU : MeasurableSet U) (i : I) :
    Measurable (fun z : Z ↦ if lost sel i then 0 else (hit home U i).indicator (1 : Z → ℝ≥0∞) z) := by
  by_cases hi : lost sel i
  · simp only [hi, ite_true]
    exact measurable_const
  · simp only [hi, ite_false]
    exact measurable_const.indicator (s.measurableSet_warmTransportClosedTerminalEvent F r home U hHome hU i)

theorem measurable_warmTransportObservedTerminalCount
    (sel : R → Bool) {home U : Set (Torus b.side)} (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    Measurable (s.warmTransportObservedTerminalCount F r sel home U) :=
  Finset.measurable_fun_sum _ fun i _ ↦ s.measurable_observedTerminalSummand F r sel hHome hU i

/-- Every observed retained mark is an eligible original mark at the
same physical position. -/
theorem warmTransportObservedTerminalCount_le_eligible
    (sel : R → Bool) (home U : Set (Torus b.side)) (z : Z) :
    s.warmTransportObservedTerminalCount F r sel home U z ≤ s.warmTransportEligibleTerminalCount U z.1 := by
  unfold warmTransportObservedTerminalCount warmTransportEligibleTerminalCount
  refine Finset.sum_le_sum_of_injOn (fun i : I ↦ i.val) Subtype.val_injective.injOn
    (fun _ _ ↦ Finset.mem_univ _) ?_ (fun _ _ _ ↦ bot_le)
  intro i _
  by_cases hl : lost sel i
  · simp only [hl, ite_true, zero_le]
  · rw [ite_eq_right hl]
    by_cases hi : z ∈ hit home U i
    · simp only [indicator_of_mem hi, indicator_of_mem hi.1, Pi.one_apply, le_rfl]
    · rw [indicator_of_notMem hi]
      exact zero_le

/-- The change in absolute density deviation is bounded by the number
of eligible marks lost from the same record. The additive form works
directly with the physical integral and unnormalized branch laws. -/
theorem lintegral_abs_observed_add_observed_le_eligible
    (sel : R → Bool) {home U : Set (Torus b.side)} (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (ν : Measure Z) {d : ℝ} (hd : 0 < d) (e : ℝ) :
    let obs (z : Z) := (s.warmTransportObservedTerminalCount F r sel home U z).toReal / d
    let elig (z : Z) := (s.warmTransportEligibleTerminalCount U z.1).toReal / d
    (∫⁻ z, ENNReal.ofReal |obs z - e| ∂ν) + (∫⁻ z, ENNReal.ofReal (obs z) ∂ν) ≤
      (∫⁻ z, ENNReal.ofReal |elig z - e| ∂ν) + (∫⁻ z, ENNReal.ofReal (elig z) ∂ν) := by
  intro obs elig
  have hO : Measurable obs :=
    (s.measurable_warmTransportObservedTerminalCount F r sel hHome hU).ennreal_toReal.div_const _
  have hE : Measurable elig :=
    ((s.measurable_warmTransportEligibleTerminalCount hU).comp measurable_fst).ennreal_toReal.div_const _
  have hOD : Measurable (fun z ↦ ENNReal.ofReal |obs z - e|) :=
    (hO.sub measurable_const).abs.ennreal_ofReal
  have hED : Measurable (fun z ↦ ENNReal.ofReal |elig z - e|) :=
    (hE.sub measurable_const).abs.ennreal_ofReal
  rw [← lintegral_add_left hOD, ← lintegral_add_left hED]
  apply lintegral_mono
  intro z
  have hFin : s.warmTransportEligibleTerminalCount U z.1 ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    by_cases hi : s.physicalFreezeEnds z.1 i 0 ∈ U
    · simpa only [indicator_of_mem hi, Pi.one_apply] using ENNReal.one_ne_top
    · simpa only [indicator_of_notMem hi] using ENNReal.zero_ne_top
  have hOE : obs z ≤ elig z := div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hFin (s.warmTransportObservedTerminalCount_le_eligible F r sel home U z)) hd.le
  have hO₀ : 0 ≤ obs z := div_nonneg ENNReal.toReal_nonneg hd.le
  have hE₀ : 0 ≤ elig z := hO₀.trans hOE
  change ENNReal.ofReal |obs z - e| + ENNReal.ofReal (obs z) ≤
    ENNReal.ofReal |elig z - e| + ENNReal.ofReal (elig z)
  rw [← ENNReal.ofReal_add (abs_nonneg _) hO₀, ← ENNReal.ofReal_add (abs_nonneg _) hE₀]
  apply ENNReal.ofReal_le_ofReal
  have h := abs_sub_le (obs z) (elig z) e
  rw [abs_of_nonpos (sub_nonpos.mpr hOE)] at h
  linarith only [h]

variable [Fintype s.Exposed] [Fintype s.Exterior]
variable (v : Interaction) (reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "law" => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill

/-- Integrating the observed count recovers the actual retained terminal
mass without changing normalization. -/
theorem sum_lintegral_warmTransportObservedTerminalCount_eq_retained (q : ℝ)
    (home U : Set (Torus b.side)) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    (∑ sel : R → Bool, ∫⁻ z, s.warmTransportObservedTerminalCount F r sel home U z ∂law q sel) =
      s.warmTransportClosedRetainedTerminalMass F v r reg clearance cap visitors fill q home U := by
  unfold warmTransportClosedRetainedTerminalMass
  apply Finset.sum_congr rfl
  intro sel _
  unfold warmTransportObservedTerminalCount
  rw [lintegral_finsetSum _ (fun i _ ↦ s.measurable_observedTerminalSummand F r sel hHome hU i)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : lost sel i
  · simp only [hi, ite_true, lintegral_zero]
  · simp only [hi, ite_false]
    rw [lintegral_indicator (s.measurableSet_warmTransportClosedTerminalEvent F r home U hHome hU i)]
    exact setLIntegral_one _

end
end BoseEinstein.OpenArmWholePeriodStitch
