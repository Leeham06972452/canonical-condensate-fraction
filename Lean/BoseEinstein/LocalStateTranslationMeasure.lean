import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial marginals of a stationary spectral mixture
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

variable {I X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The measure obtained by mixing the squared position amplitudes of a family of L² waves. -/
def spectralSpatialMeasure (w : I → ℝ) (ψ : I → Lp ℂ 2 μ) : Measure X :=
  Measure.sum fun j ↦ μ.withDensity (fun x ↦ ENNReal.ofReal (w j * ‖ψ j x‖ ^ 2))

theorem integral_lp_norm_sq (ψ : Lp ℂ 2 μ) : (∫ x, ‖ψ x‖ ^ 2 ∂μ) = ‖ψ‖ ^ 2 := by
  calc
    (∫ x, ‖ψ x‖ ^ 2 ∂μ) = ∫ x, (⟪ψ x, ψ x⟫_ℂ).re ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)).symm)
    _ = (⟪ψ, ψ⟫_ℂ).re := by
      rw [L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)
    _ = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ

theorem summable_weighted_setIntegral_lp_norm_sq (w : I → ℝ) (ψ : I → Lp ℂ 2 μ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable (fun i ↦ w i * ‖ψ i‖ ^ 2)) (A : Set X) :
    Summable (fun i ↦ w i * ∫ x in A, ‖ψ i x‖ ^ 2 ∂μ) := by
  refine hs.of_nonneg_of_le (fun i ↦ mul_nonneg (hw i) (integral_nonneg (fun _ ↦ sq_nonneg _))) ?_
  intro i
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [← integral_lp_norm_sq]
  exact setIntegral_le_integral ((Lp.memLp (ψ i)).integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- A spectral spatial measure evaluated on a measurable set is the mixed restricted L² mass. -/
theorem spectralSpatialMeasure_apply (w : I → ℝ) (ψ : I → Lp ℂ 2 μ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable (fun i ↦ w i * ‖ψ i‖ ^ 2)) {A : Set X}
    (hA : MeasurableSet A) :
    spectralSpatialMeasure w ψ A = ENNReal.ofReal (∑' i, w i * ∫ x in A, ‖ψ i x‖ ^ 2 ∂μ) := by
  rw [spectralSpatialMeasure, Measure.sum_apply _ hA, ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ mul_nonneg (hw i) (integral_nonneg (fun _ ↦ sq_nonneg _)))
    (summable_weighted_setIntegral_lp_norm_sq w ψ hw hs A)]
  refine tsum_congr (fun i ↦ ?_)
  rw [withDensity_apply _ hA, ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal
    (((Lp.memLp (ψ i)).integrable_norm_pow (by norm_num)).integrableOn.const_mul _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (hw i) (sq_nonneg _))).symm

/-- Stationarity of the diagonal spatial expectations against bounded nonnegative tests. -/
def spectralSpatialStationary {G : Type*} (w : I → ℝ) (ψ : I → Lp ℂ 2 μ)
    (shift : G → X → X) : Prop :=
  ∀ (z : G) (f : X → ℝ), Measurable f → (∀ x, 0 ≤ f x) → (∃ M : ℝ, ∀ x, f x ≤ M) →
    (∑' i, w i * ∫ x, f (shift z x) * ‖ψ i x‖ ^ 2 ∂μ) =
      ∑' i, w i * ∫ x, f x * ‖ψ i x‖ ^ 2 ∂μ

theorem spectralSpatialStationary.map_eq {G : Type*} {w : I → ℝ} {ψ : I → Lp ℂ 2 μ}
    {shift : G → X → X} (h : spectralSpatialStationary w ψ shift)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable (fun i ↦ w i * ‖ψ i‖ ^ 2))
    (hShift : ∀ z, Measurable (shift z)) (z : G) :
    (spectralSpatialMeasure w ψ).map (shift z) = spectralSpatialMeasure w ψ := by
  ext A hA
  rw [Measure.map_apply (hShift z) hA, spectralSpatialMeasure_apply w ψ hw hs (hShift z hA),
    spectralSpatialMeasure_apply w ψ hw hs hA]
  let f := A.indicator (fun _ ↦ (1 : ℝ))
  have h₀ (x : X) : 0 ≤ f x := by by_cases hx : x ∈ A <;> simp [f, hx]
  have h₁ (x : X) : f x ≤ 1 := by by_cases hx : x ∈ A <;> simp [f, hx]
  have hTest := h z f (measurable_const.indicator hA) h₀ ⟨1, h₁⟩
  have hPre (i : I) (x : X) : f (shift z x) * ‖ψ i x‖ ^ 2 =
      (shift z ⁻¹' A).indicator (fun y ↦ ‖ψ i y‖ ^ 2) x := by
    by_cases hx : shift z x ∈ A <;> simp [f, hx]
  have hSet (i : I) (x : X) : f x * ‖ψ i x‖ ^ 2 = A.indicator (fun y ↦ ‖ψ i y‖ ^ 2) x := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  simp_rw [hPre, hSet, integral_indicator (hShift z hA), integral_indicator hA] at hTest
  rw [hTest]

/-- An invariant finite measure on a compact group is normalized Haar measure times its mass. -/
theorem stationary_measure_real_apply {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G] [T2Space G] [CompactSpace G]
    [SecondCountableTopology G] (ν η : Measure G) [IsFiniteMeasure ν]
    [ν.IsAddLeftInvariant] [η.IsAddHaarMeasure] (hη : 0 < η.real univ) (Q : Set G) :
    ν.real Q = (η.real Q / η.real univ) * ν.real univ := by
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace ν η
  have hApply (A : Set G) : ν.real A = (ν.addHaarScalarFactor η : ℝ) * η.real A := by
    have hA := congrArg (fun m : Measure G ↦ m A) h
    change ν A = (ν.addHaarScalarFactor η • η) A at hA
    rw [measureReal_def, measureReal_def, hA, Measure.smul_apply]
    change ((ν.addHaarScalarFactor η : ℝ≥0∞) * η A).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [hApply Q, hApply univ]
  field_simp

/-- A translation-equivariant coordinate projects an invariant configuration law to a stationary
coordinate law. -/
theorem isAddLeftInvariant_map_of_equivariant {G : Type*} [Add G] [MeasurableSpace G]
    (ν : Measure X) (f : X → G) (hf : Measurable f) (T : G → X → X)
    (hT : ∀ z, Measurable (T z)) (hInv : ∀ z, ν.map (T z) = ν)
    (hComm : ∀ z x, f (T z x) = z + f x) (hAdd : ∀ z : G, Measurable (z + ·)) :
    (ν.map f).IsAddLeftInvariant := by
  constructor
  intro z
  rw [Measure.map_map (hAdd z) hf, ← show f ∘ T z = (z + ·) ∘ f from funext (hComm z),
    ← Measure.map_map hf (hT z), hInv z]

/-- A coordinate of a stationary, finite spectral family has a constant spatial density. -/
theorem spectralSpatialStationary.tsum_setIntegral_eq {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] {w : I → ℝ}
    {ψ : I → Lp ℂ 2 μ} {shift : G → X → X} (h : spectralSpatialStationary w ψ shift)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable (fun i ↦ w i * ‖ψ i‖ ^ 2)) (f : X → G)
    (hf : Measurable f) (hShift : ∀ z, Measurable (shift z))
    (hComm : ∀ z x, f (shift z x) = z + f x) (η : Measure G) [η.IsAddHaarMeasure]
    (hη : 0 < η.real univ) {Q : Set G} (hQ : MeasurableSet Q) :
    (∑' i, w i * ∫ x in f ⁻¹' Q, ‖ψ i x‖ ^ 2 ∂μ) =
      (η.real Q / η.real univ) * ∑' i, w i * ‖ψ i‖ ^ 2 := by
  let ν := spectralSpatialMeasure w ψ
  let τ := ν.map f
  have hNonneg (A : Set X) : 0 ≤ ∑' i, w i * ∫ x in A, ‖ψ i x‖ ^ 2 ∂μ :=
    tsum_nonneg (fun i ↦ mul_nonneg (hw i) (integral_nonneg (fun _ ↦ sq_nonneg _)))
  have hMass : τ univ = ENNReal.ofReal (∑' i, w i * ‖ψ i‖ ^ 2) := by
    dsimp only [τ, ν]
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ,
      spectralSpatialMeasure_apply w ψ hw hs MeasurableSet.univ]
    simp only [Measure.restrict_univ, integral_lp_norm_sq]
  let : IsFiniteMeasure τ := ⟨hMass ▸ ENNReal.ofReal_lt_top⟩
  let : τ.IsAddLeftInvariant := isAddLeftInvariant_map_of_equivariant ν f hf shift hShift
    (h.map_eq hw hs hShift) hComm (fun _ ↦ measurable_const.add measurable_id)
  have hQ' : τ.real Q = ∑' i, w i * ∫ x in f ⁻¹' Q, ‖ψ i x‖ ^ 2 ∂μ := by
    dsimp only [τ, ν]
    rw [measureReal_def, Measure.map_apply hf hQ, spectralSpatialMeasure_apply w ψ hw hs (hf hQ),
      ENNReal.toReal_ofReal (hNonneg _)]
  have hMass' : τ.real univ = ∑' i, w i * ‖ψ i‖ ^ 2 := by
    rw [measureReal_def, hMass, ENNReal.toReal_ofReal (tsum_nonneg (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)))]
  rw [← hQ', ← hMass', stationary_measure_real_apply τ η hη]

end
end BoseEinstein
