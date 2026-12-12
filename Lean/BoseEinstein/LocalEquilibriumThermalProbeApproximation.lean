import BoseEinstein.LocalEquilibriumDyadicFieldGeometry
import BoseEinstein.ThermalCovarianceFourier
import Mathlib.MeasureTheory.Function.Floor

/-! # Finite spatial probes approximate the continuous-field Weyl test -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

def dyadicThermalProbeIndices (R n : ℕ) : Finset (Fin 3 → ℤ) :=
  (dyadicFieldEdgeIndices (R + 3) n).image Prod.fst

theorem measurable_dyadicFieldIndex (n : ℕ) : Measurable (dyadicFieldIndex n) := by
  apply Measurable.of_eval
  intro j
  exact Int.measurable_floor.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.div_const (dyadicFieldMesh n))

private theorem measurable_dyadicFieldApproximation_value (n : ℕ) :
    Measurable (fun x : Position ↦ (dyadicFieldApproximation n x : Position)) :=
  (measurable_of_countable (dyadicFieldPosition n)).comp (measurable_dyadicFieldIndex n)

private theorem dyadicFieldApproximation_norm_le {R : ℕ} (n : ℕ) {x : Position}
    (hx : ‖x‖ ≤ R) : ‖(dyadicFieldApproximation n x : Position)‖ ≤ (R : ℝ) + 3 := by
  have h := dist_triangle (dyadicFieldApproximation n x : Position) x 0
  rw [dist_zero_right, dist_zero_right] at h
  have hm : dyadicFieldMesh n ≤ 1 := by
    unfold dyadicFieldMesh
    exact pow_le_one₀ (by norm_num) (by norm_num)
  linarith [dist_dyadicFieldApproximation_le n x]

private theorem dyadicFieldIndex_mem_thermalProbeIndices {R n : ℕ} {x : Position} (hx : ‖x‖ ≤ R) :
    dyadicFieldIndex n x ∈ dyadicThermalProbeIndices R n := by
  let k := dyadicFieldIndex n x
  have h : ‖dyadicFieldPosition n k‖ ≤ ((R + 3 : ℕ) : ℝ) := by
    change ‖(dyadicFieldApproximation n x : Position)‖ ≤ _
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact dyadicFieldApproximation_norm_le n hx
  have he := mem_dyadicFieldEdgeIndices_of_close k k h
    (by rw [dist_self]; exact mul_nonneg (by norm_num) (dyadicFieldMesh_pos n).le)
  exact Finset.mem_image_of_mem _ he

/-- Exact weight of the spatial probe in a cell of the dyadic rounding map. -/
def dyadicThermalProbeWeight (f : Position → ℂ) (n : ℕ) (k : Fin 3 → ℤ) : ℂ :=
  ∫ x in {x | dyadicFieldIndex n x = k}, f x

/-- A finite spatial probe that integrates the test on each dyadic cell and
evaluates the field at the cell's dyadic corner. -/
def dyadicThermalProbe (R n : ℕ) (f : Position → ℂ) (g : Position → ℂ) : ℂ :=
  ∑ k : dyadicThermalProbeIndices R n, dyadicThermalProbeWeight f n k *
    g (dyadicFieldPosition n k)

/-- The finite probe is the exact integral against the field composed with
the dyadic rounding map. -/
theorem dyadicThermalProbe_eq_integral (R n : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0) (g : Position → ℂ) :
    dyadicThermalProbe R n f g = ∫ x, f x * g (dyadicFieldApproximation n x) := by
  classical
  let B (k : Fin 3 → ℤ) := {x | dyadicFieldIndex n x = k}
  have hB (k : Fin 3 → ℤ) : MeasurableSet (B k) :=
    measurable_dyadicFieldIndex n (measurableSet_singleton k)
  let a (k : Fin 3 → ℤ) := (B k).indicator (fun x ↦ f x * g (dyadicFieldPosition n k))
  have ha (k : Fin 3 → ℤ) : Integrable (a k) :=
    (hf.mul_const _).indicator (hB k)
  unfold dyadicThermalProbe
  change (∑ k ∈ (dyadicThermalProbeIndices R n).attach,
    dyadicThermalProbeWeight f n k * g (dyadicFieldPosition n k)) = _
  rw [Finset.sum_attach (dyadicThermalProbeIndices R n)
    (fun k : Fin 3 → ℤ ↦ dyadicThermalProbeWeight f n k * g (dyadicFieldPosition n k))]
  have hterm (k : Fin 3 → ℤ) : dyadicThermalProbeWeight f n k * g (dyadicFieldPosition n k) =
      ∫ x, a k x := by
    rw [show a k = (B k).indicator (fun x ↦ f x * g (dyadicFieldPosition n k)) from rfl,
      integral_indicator (hB k), integral_mul_const, dyadicThermalProbeWeight]
  simp_rw [hterm]
  rw [← integral_finsetSum _ (fun k _ ↦ ha k)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change (∑ k ∈ dyadicThermalProbeIndices R n, a k x) = f x * g (dyadicFieldApproximation n x)
  by_cases hx : ‖x‖ ≤ (R : ℝ)
  · have hk := dyadicFieldIndex_mem_thermalProbeIndices (n := n) hx
    rw [Finset.sum_eq_single_of_mem (dyadicFieldIndex n x) hk]
    · exact indicator_of_mem (by rfl) _
    · intro k _ hne
      exact indicator_of_notMem (fun h ↦ hne h.symm) _
  · have hzero := hSupport x (lt_of_not_ge hx)
    rw [hzero, zero_mul]
    exact Finset.sum_eq_zero fun k _ ↦ by by_cases h : x ∈ B k <;> simp [a, h, hzero]

/-- Dyadic finite probes converge to the spatial integral against every
continuous field, for any integrable test vanishing outside a bounded ball. -/
theorem tendsto_dyadicThermalProbe (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0)
    {g : Position → ℂ} (hg : Continuous g) :
    Tendsto (fun n ↦ dyadicThermalProbe R n f g) atTop (𝓝 (∫ x, f x * g x)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Position) ((R : ℝ) + 3)).exists_bound_of_continuousOn
    hg.continuousOn
  simp_rw [dyadicThermalProbe_eq_integral R _ hf hSupport g]
  have hMeas (n : ℕ) :
      AEStronglyMeasurable (fun x ↦ f x * g (dyadicFieldApproximation n x)) volume :=
    hf.aestronglyMeasurable.mul (hg.measurable.comp
      (measurable_dyadicFieldApproximation_value n)).aestronglyMeasurable
  have hDom (n : ℕ) (x : Position) :
      ‖f x * g (dyadicFieldApproximation n x)‖ ≤ ‖f x‖ * C := by
    rw [norm_mul]
    by_cases hx : ‖x‖ ≤ (R : ℝ)
    · refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
      exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact dyadicFieldApproximation_norm_le n hx)
    · rw [hSupport x (lt_of_not_ge hx), norm_zero, zero_mul, zero_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖ * C)
    (.of_forall hMeas) (.of_forall fun n ↦ .of_forall (hDom n)) (hf.norm.mul_const C)
    (.of_forall fun x ↦ ?_)
  exact ((hg.tendsto x).comp (tendsto_dyadicFieldApproximation x)).const_mul (f x)

/-- The dyadic Fourier phase with the same physical normalization as the
periodic Weyl continuum limit. -/
def thermalProbePlaneWave (p : Fin 3 → ℝ) (x : Position) : ℂ :=
  Complex.exp ((↑(-⟪x, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I)

theorem norm_thermalProbePlaneWave (p : Fin 3 → ℝ) (x : Position) :
    ‖thermalProbePlaneWave p x‖ = 1 := by
  rw [thermalProbePlaneWave, Complex.norm_exp]
  simp

theorem tendsto_dyadicThermalProbe_fourier (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0) (p : Fin 3 → ℝ) :
    Tendsto (fun n ↦ dyadicThermalProbe R n f (thermalProbePlaneWave p)) atTop
      (𝓝 (thermalFourierAmplitude f p)) := by
  rw [thermalFourierAmplitude_eq]
  have h : Continuous (thermalProbePlaneWave p) := by unfold thermalProbePlaneWave; fun_prop
  convert tendsto_dyadicThermalProbe R hf hSupport h using 2
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

theorem norm_dyadicThermalProbe_fourier_le (R n : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0) (p : Fin 3 → ℝ) :
    ‖dyadicThermalProbe R n f (thermalProbePlaneWave p)‖ ≤ ∫ x, ‖f x‖ := by
  rw [dyadicThermalProbe_eq_integral R n hf hSupport]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (.of_forall fun x ↦ by
      change ‖f x * thermalProbePlaneWave p (dyadicFieldApproximation n x)‖ = ‖f x‖
      rw [norm_mul, norm_thermalProbePlaneWave, mul_one]))

private theorem continuous_dyadicThermalProbe_planeWave (R n : ℕ) (f : Position → ℂ) :
    Continuous (fun p ↦ dyadicThermalProbe R n f (thermalProbePlaneWave p)) := by
  unfold dyadicThermalProbe thermalProbePlaneWave
  exact continuous_finsetSum _ (fun k _ ↦ by fun_prop)

/-- Finite weighted test covariances converge against every finite spectral
measure. The uniform bound is the squared integral of the test's norm. -/
theorem tendsto_dyadicThermalProbe_fourier_covariance (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0)
    (ν : Measure (Fin 3 → ℝ)) [IsFiniteMeasure ν] :
    Tendsto (fun n ↦ ∫ p, ‖dyadicThermalProbe R n f (thermalProbePlaneWave p)‖ ^ 2 ∂ν) atTop
      (𝓝 (∫ p, ‖thermalFourierAmplitude f p‖ ^ 2 ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (∫ x, ‖f x‖) ^ 2)
    (.of_forall fun n ↦
      ((continuous_dyadicThermalProbe_planeWave R n f).norm.pow 2).aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall fun p ↦ ?_) (integrable_const _) (.of_forall fun p ↦ ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_dyadicThermalProbe_fourier_le R n hf hSupport p) 2
  · exact ((tendsto_dyadicThermalProbe_fourier R hf hSupport p).norm).pow 2

/-- The classical phase in the Weyl characteristic of a coherent orbital. -/
def localFieldWeylPhase (z : ℂ) : ℂ := Complex.exp (z - conj z)

theorem continuous_localFieldWeylPhase : Continuous localFieldWeylPhase := by
  unfold localFieldWeylPhase
  fun_prop

theorem norm_localFieldWeylPhase (z : ℂ) : ‖localFieldWeylPhase z‖ = 1 := by
  rw [localFieldWeylPhase, Complex.norm_exp]
  simp

/-- The inner product of the continuous field with a compact probe, using
the convention conjugate-linear in the field. -/
def continuousFieldProbePairing (f : Position → ℂ) (φ : ContinuousMap Position ℂ) : ℂ :=
  ∫ x, f x * conj (φ x)

theorem integrable_continuousFieldProbePairing_integrand (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0)
    (φ : ContinuousMap Position ℂ) : Integrable (fun x ↦ f x * conj (φ x)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Position) (R : ℝ)).exists_bound_of_continuousOn
    φ.continuous.continuousOn
  refine (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul (continuous_star.comp φ.continuous).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_conj]
  by_cases hx : ‖x‖ ≤ (R : ℝ)
  · exact mul_le_mul_of_nonneg_left (hC x (by rwa [Metric.mem_closedBall, dist_zero_right])) (norm_nonneg _)
  · rw [hSupport x (lt_of_not_ge hx), norm_zero, zero_mul, zero_mul]

private theorem continuous_dyadicThermalProbe_conj (R n : ℕ) (f : Position → ℂ) :
    Continuous (fun φ : ContinuousMap Position ℂ ↦ dyadicThermalProbe R n f (fun x ↦ conj (φ x))) := by
  unfold dyadicThermalProbe
  exact continuous_finsetSum _ (fun k _ ↦ by fun_prop)

theorem measurable_continuousFieldProbePairing (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0) :
    Measurable (continuousFieldProbePairing f) := by
  refine measurable_of_tendsto_metrizable (fun n ↦ (continuous_dyadicThermalProbe_conj R n f).measurable)
    (tendsto_pi_nhds.mpr fun φ ↦ ?_)
  exact tendsto_dyadicThermalProbe R hf hSupport (continuous_star.comp φ.continuous)

/-- Under any finite law on continuous fields, the finite Weyl phase tends
to the phase of the integrated spatial orbital. -/
theorem tendsto_integral_dyadicThermalProbe_weyl (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0)
    (μ : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure μ] :
    Tendsto (fun n ↦ ∫ φ, localFieldWeylPhase (dyadicThermalProbe R n f (fun x ↦ conj (φ x))) ∂μ)
      atTop (𝓝 (∫ φ, localFieldWeylPhase (continuousFieldProbePairing f φ) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (.of_forall fun n ↦ (continuous_localFieldWeylPhase.comp
      (continuous_dyadicThermalProbe_conj R n f)).aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall fun φ ↦ (norm_localFieldWeylPhase _).le)
    (integrable_const _) (.of_forall fun φ ↦ ?_)
  exact (continuous_localFieldWeylPhase.tendsto _).comp
    (tendsto_dyadicThermalProbe R hf hSupport (continuous_star.comp φ.continuous))

end
end BoseEinstein
