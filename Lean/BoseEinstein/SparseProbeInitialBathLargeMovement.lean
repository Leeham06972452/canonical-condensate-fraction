import BoseEinstein.SparseProbeWarmInitialProposalTail

/-! The localized initial bath movement cost vanishes with the buffer
duration under the free-path comparison. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener
open scoped ENNReal

open private measurePreserving_sparseProbe_scaleWiener from BoseEinstein.SparseProbeBathContact

noncomputable section

/-- A path-size cutoff costs a vanishing factor even after paying the
two cubic covering factors in the initial bath estimate. -/
theorem exists_sparseProbe_freeBathLargeMovement_weighted_le :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {s radius : ℝ}, 0 ≤ s → s ≤ 1 → 0 < radius →
      (∫⁻ f : HalfIncrementPath, {f : HalfIncrementPath | radius < 3 * ‖f‖}.indicator
        (fun f ↦ ENNReal.ofReal ((1 + 3 * ‖f‖) ^ 6)) f ∂freeHalfIncrementLaw s) ≤
        ENNReal.ofReal (Real.sqrt s / radius) * K := by
  let P : Measure HalfIncrementPath := Measure.pi fun _ : Fin 3 ↦ wiener
  let H (f : HalfIncrementPath) := (1 + 6 * ‖f‖) ^ (7 : ℕ)
  have hP : MemLp (id : HalfIncrementPath → HalfIncrementPath) 7 P := by
    apply memLp_pi_iff.mpr
    intro j
    exact (IsGaussian.memLp_id wiener 7 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 3 ↦ wiener) j)
  have hH : Integrable H P := by
    have hConst : MemLp (fun _ : HalfIncrementPath ↦ (1 : ℝ)) 7 P := memLp_const 1
    have hNorm : MemLp (fun f : HalfIncrementPath ↦ ‖f‖) 7 P := hP.norm
    have hScale : MemLp (fun f : HalfIncrementPath ↦ 6 * ‖f‖) 7 P := hNorm.const_mul 6
    have hLp : MemLp (fun f : HalfIncrementPath ↦ 1 + 6 * ‖f‖) 7 P := hConst.add hScale
    have hInt := hLp.integrable_norm_pow (by norm_num : (7 : ℕ) ≠ 0)
    have hEq (f : HalfIncrementPath) : ‖(1 + 6 * ‖f‖ : ℝ)‖ = 1 + 6 * ‖f‖ :=
      Real.norm_of_nonneg (by positivity)
    simpa only [H, hEq] using hInt
  let K := ∫⁻ f, ENNReal.ofReal (H f) ∂P
  have hK : K ≠ ∞ := by
    unfold K
    rw [← ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ (fun f ↦ by unfold H; positivity))]
    exact ENNReal.ofReal_ne_top
  refine ⟨K, hK, ?_⟩
  intro s radius hs hs₁ hradius
  let F (f : HalfIncrementPath) := {f : HalfIncrementPath | radius < 3 * ‖f‖}.indicator
    (fun f ↦ ENNReal.ofReal ((1 + 3 * ‖f‖) ^ 6)) f
  have hSet : MeasurableSet {f : HalfIncrementPath | radius < 3 * ‖f‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.const_mul _)
  have hF : Measurable F := by
    unfold F
    exact (((continuous_norm.measurable.const_mul 3).const_add 1).pow_const 6).ennreal_ofReal.indicator hSet
  change (∫⁻ f, F f ∂freeHalfIncrementLaw s) ≤ _
  rw [← (measurePreserving_sparseProbe_scaleWiener s).lintegral_comp hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hS : Real.sqrt (2 * s) ≤ 2 * Real.sqrt s := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
  have hS₁ : Real.sqrt s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hs₁
  apply lintegral_mono
  intro f
  let U := 3 * ‖Real.sqrt (2 * s) • f‖
  have hU : U ≤ Real.sqrt s * (6 * ‖f‖) := by
    unfold U
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h := mul_le_mul_of_nonneg_right hS (norm_nonneg f)
    linarith only [h]
  have hU₁ : U ≤ 6 * ‖f‖ := hU.trans (mul_le_of_le_one_left (by positivity) hS₁)
  change F (Real.sqrt (2 * s) • f) ≤ _
  by_cases h : radius < U
  · unfold F
    rw [Set.indicator_of_mem (show Real.sqrt (2 * s) • f ∈ {f : HalfIncrementPath | radius < 3 * ‖f‖} from h)]
    change ENNReal.ofReal ((1 + U) ^ 6) ≤ ENNReal.ofReal (Real.sqrt s / radius) * ENNReal.ofReal (H f)
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.sqrt_nonneg _) hradius.le)]
    apply ENNReal.ofReal_le_ofReal
    have hRadius : 1 ≤ (Real.sqrt s / radius) * (1 + 6 * ‖f‖) := by
      have hh : radius ≤ Real.sqrt s * (6 * ‖f‖) := h.le.trans hU
      have hh' : radius ≤ Real.sqrt s * (1 + 6 * ‖f‖) :=
        hh.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hradius).mpr (by simpa only [one_mul] using hh')
    have hPos : 0 ≤ U := by unfold U; positivity
    calc
      _ ≤ (1 + 6 * ‖f‖) ^ 6 := pow_le_pow_left₀ (by positivity) (add_le_add_right hU₁ _) 6
      _ ≤ ((Real.sqrt s / radius) * (1 + 6 * ‖f‖)) * (1 + 6 * ‖f‖) ^ 6 :=
        le_mul_of_one_le_left (by positivity) hRadius
      _ = _ := by unfold H; ring
  · unfold F
    rw [Set.indicator_of_notMem (show Real.sqrt (2 * s) • f ∉ {f : HalfIncrementPath | radius < 3 * ‖f‖} from h)]
    exact bot_le

end
end BoseEinstein
