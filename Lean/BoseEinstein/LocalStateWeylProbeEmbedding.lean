import BoseEinstein.LocalStateWeylThermalReference
import BoseEinstein.ScatteringTrialPeriodicProfile

/-!
# The physical Fourier coefficients of a local probe in a periodic box
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

open private scatteringTrialCenteredCube measurableSet_scatteringTrialCenteredCube
  measurePreserving_scatteringTrialCenteredPosition closedBall_subset_scatteringTrialCenteredCube
  from BoseEinstein.ScatteringTrialPeriodicProfile

private theorem planeWave_conj_project_center (L : SideLength) (k : Mode) (x : Position) :
    conj (planeWave L k (torusProjectLocalPosition L 0 x)) =
      (((Real.sqrt (L.val ^ 3))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((↑(-⟪x, WithLp.toLp 2 (momentumGridPoint (thermalMomentumMesh L) k)⟫_ℝ) : ℂ) *
          Complex.I) := by
  have h (j : Fin 3) : conj (fourier (k j) ((x j : ℝ) : AddCircle L.val)) =
      Complex.exp ((↑(-(x j * (thermalMomentumMesh L * (k j : ℝ)))) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
      thermalMomentumMesh]
    push_cast
    ring
  have hInner : ⟪x, WithLp.toLp 2 (momentumGridPoint (thermalMomentumMesh L) k)⟫_ℝ =
      ∑ j, x j * (thermalMomentumMesh L * (k j : ℝ)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply', RCLike.conj_to_real, momentumGridPoint]
  simp only [planeWave, torusProjectLocalPosition, Pi.zero_apply, add_zero, map_mul,
    Complex.conj_ofReal, map_prod, h, ← Complex.ofReal_inv, ← Complex.exp_sum, hInner,
    ← Finset.sum_neg_distrib]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]

/-- The centered torus embedding of a probe agrees with its physical
Fourier amplitude in every normalized finite-box plane wave. -/
theorem integral_planeWave_conj_embeddedProbe (L : SideLength) (k : Mode)
    {f : Position → ℂ} (hf : Measurable f) {S : ℝ} (hS : S < L.val / 2)
    (hs : ∀ x : Position, S < ‖x‖ → f x = 0) :
    (∫ x : Torus L, conj (planeWave L k x) * f (centeredPosition L x)) = weylProbeCoefficient L f k := by
  let p := momentumGridPoint (thermalMomentumMesh L) k
  let G (x : Position) := Complex.exp ((↑(-⟪x, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I) * f x
  let c : ℂ := ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ)
  let Q := scatteringTrialCenteredCube L
  have hG : Measurable G := by
    have hPhase : Continuous (fun x : Position ↦ Complex.exp ((↑(-⟪x, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I)) :=
      by fun_prop
    exact hPhase.measurable.mul hf
  have hMap := measurePreserving_scatteringTrialCenteredPosition L
  have hzero (x : Position) (hx : x ∉ Q) : G x = 0 := by
    have hdist : S < ‖x‖ := lt_of_not_ge fun hle ↦ hx
      (closedBall_subset_scatteringTrialCenteredCube L hS (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hle))
    simp only [G, hs x hdist, mul_zero]
  have hpoint (x : Torus L) : conj (planeWave L k x) * f (centeredPosition L x) =
      c * G (centeredPosition L x) := by
    have hx : torusProjectLocalPosition L 0 (centeredPosition L x) = x := by
      simpa only [torusLocalPosition, sub_zero] using torusProjectLocalPosition_torusLocalPosition L 0 x
    rw [← hx, planeWave_conj_project_center, mul_assoc]
    rw [hx]
  calc
    _ = ∫ x : Torus L, c * G (centeredPosition L x) := integral_congr_ae (Eventually.of_forall hpoint)
    _ = c * ∫ x : Torus L, G (centeredPosition L x) := integral_const_mul _ _
    _ = c * ∫ x in Q, G x := by
      congr 1
      rw [← hMap.map_eq, integral_map hMap.measurable.aemeasurable hG.aestronglyMeasurable]
    _ = c * ∫ x, G x := by
      rw [← integral_indicator (measurableSet_scatteringTrialCenteredCube L)]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Q
        · exact indicator_of_mem hx _
        · rw [indicator_of_notMem hx, hzero x hx])
    _ = _ := by
      rw [weylProbeCoefficient, thermalFourierAmplitude_eq]
      rfl

end
end BoseEinstein
