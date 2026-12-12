import BoseEinstein.SparseProbeBridgeBinGaussianMajorant

/-! Measure domination for the Gaussian start and increment of a
proposal bin, with a reference center independent of the original pin. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

/-- Recover the start from the independent Gaussian residual and
increment, including the exact conditional shift. -/
def sparseProbeRegressionGaussianMeasure (m c a : ℝ) (v d : ℝ≥0) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 v).prod (gaussianReal a d)).map
    (fun p ↦ (m - c * (p.2 - a) + p.1, p.2))

private theorem measurable_sparseProbe_regressionPDF (m c a : ℝ) (v d : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianPDF (m - c * (p.2 - a)) v p.1 * gaussianPDF a d p.2) := by
  have h₁ : Measurable (fun p : ℝ × ℝ ↦ (m - c * (p.2 - a), v, p.1)) := by fun_prop
  exact (measurable_uncurry_gaussianPDF.comp h₁).mul ((measurable_gaussianPDF a d).comp measurable_snd)

set_option maxHeartbeats 700000 in
theorem sparseProbeRegressionGaussianMeasure_eq_withDensity (m c a : ℝ) {v d : ℝ≥0}
    (hv : 0 < v) (hd : 0 < d) :
    sparseProbeRegressionGaussianMeasure m c a v d =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        (fun p ↦ gaussianPDF (m - c * (p.2 - a)) v p.1 * gaussianPDF a d p.2) := by
  let g (z : ℝ) := m - c * (z - a)
  let P (p : ℝ × ℝ) := (g p.2 + p.1, p.2)
  have hP : Measurable P := by unfold P g; fun_prop
  let D (p : ℝ × ℝ) := gaussianPDF (g p.2) v p.1
  have hD : Measurable D := by
    have h : Measurable (fun p : ℝ × ℝ ↦ (g p.2, v, p.1)) := by unfold g; fun_prop
    exact measurable_uncurry_gaussianPDF.comp h
  let U := gaussianPDF a d
  have hU : Measurable U := measurable_gaussianPDF a d
  have hSlice (z : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ x, f (P (x, z)) ∂gaussianReal 0 v) = ∫⁻ x, D (x, z) * f (x, z) := by
    let q (x : ℝ) := (x, z)
    have hq : Measurable (f ∘ q) := hf.comp (measurable_id.prodMk measurable_const)
    have hG : Measurable (fun x : ℝ ↦ g z + x) := by fun_prop
    change (∫⁻ x, (f ∘ q) (g z + x) ∂gaussianReal 0 v) = _
    rw [← lintegral_map hq hG, gaussianReal_map_const_add, zero_add,
      gaussianReal_of_var_ne_zero _ hv.ne', lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF _ _) hq]
    rfl
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  change (∫⁻ p, f p ∂((gaussianReal 0 v).prod (gaussianReal a d)).map P) =
    ∫⁻ p, f p ∂((volume : Measure ℝ).prod volume).withDensity (fun p ↦ D p * U p.2)
  rw [lintegral_map hf hP]
  change (∫⁻ p, (f ∘ P) p ∂(gaussianReal 0 v).prod (gaussianReal a d)) = _
  rw [lintegral_prod_symm' _ (hf.comp hP)]
  change (∫⁻ z, ∫⁻ x, f (P (x, z)) ∂gaussianReal 0 v ∂gaussianReal a d) = _
  simp_rw [hSlice _ hf]
  have hI : Measurable (fun z : ℝ ↦ ∫⁻ x : ℝ, (D * f) (x, z)) :=
    (hD.mul hf).lintegral_prod_left'
  have hDensity : Measurable (D * (U ∘ Prod.snd)) := hD.mul (hU.comp measurable_snd)
  have hIntegrand : Measurable ((D * (U ∘ Prod.snd)) * f) := hDensity.mul hf
  change _ = ∫⁻ p, f p ∂((volume : Measure ℝ).prod volume).withDensity (D * (U ∘ Prod.snd))
  change (∫⁻ z, ∫⁻ x, (D * f) (x, z) ∂volume ∂gaussianReal a d) = _
  rw [gaussianReal_of_var_ne_zero _ hd.ne',
    lintegral_withDensity_eq_lintegral_mul _ hU hI,
    lintegral_withDensity_eq_lintegral_mul _ hDensity hf,
    lintegral_prod_symm' _ hIntegrand]
  apply lintegral_congr
  intro z
  change U z * (∫⁻ x, D (x, z) * f (x, z)) = ∫⁻ x, D (x, z) * U z * f (x, z)
  have hZ : Measurable (fun x : ℝ ↦ D (x, z) * f (x, z)) :=
    (hD.mul hf).comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_const_mul (U z) hZ]
  exact lintegral_congr fun x ↦ by ac_rfl

private theorem sparseProbe_prodGaussian_eq_withDensity (m : ℝ) {v d : ℝ≥0}
    (hv : 0 < v) (hd : 0 < d) :
    (gaussianReal m v).prod (gaussianReal 0 d) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        (fun p ↦ gaussianPDF m v p.1 * gaussianPDF 0 d p.2) := by
  have hEq : sparseProbeRegressionGaussianMeasure m 0 0 v d = (gaussianReal m v).prod (gaussianReal 0 d) := by
    unfold sparseProbeRegressionGaussianMeasure
    simp only [zero_mul, sub_zero]
    change ((gaussianReal 0 v).prod (gaussianReal 0 d)).map (Prod.map (fun x ↦ m + x) id) = _
    have hM : Measurable (fun x : ℝ ↦ m + x) := by fun_prop
    rw [← Measure.map_prod_map _ _ hM measurable_id, Measure.map_id,
      gaussianReal_map_const_add, zero_add]
  rw [← hEq, sparseProbeRegressionGaussianMeasure_eq_withDensity m 0 0 hv hd]
  simp only [zero_mul, sub_zero]

/-- The actual regression-coupled start and increment measure is
dominated by independent broadened Gaussian reference laws. -/
theorem sparseProbeRegressionGaussianMeasure_le (m m₀ c a : ℝ) {v d : ℝ≥0} (hv : 0 < v) (hd : 0 < d)
    (hSmall : c ^ 2 * (8 * (d : ℝ)) ≤ (v : ℝ)) :
    sparseProbeRegressionGaussianMeasure m c a v d ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp ((m - m₀ + c * a) ^ 2 / v + a ^ 2 / (2 * d))) •
        (gaussianReal m₀ (2 * v)).prod (gaussianReal 0 (4 * d)) := by
  let J := 2 * Real.sqrt 2 * Real.exp ((m - m₀ + c * a) ^ 2 / v + a ^ 2 / (2 * d))
  have hJ : 0 ≤ J := by unfold J; positivity
  rw [sparseProbeRegressionGaussianMeasure_eq_withDensity m c a hv hd,
    sparseProbe_prodGaussian_eq_withDensity m₀ (by positivity : 0 < 2 * v) (by positivity : 0 < 4 * d),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine ae_of_all _ fun p ↦ ?_
  have h := sparseProbe_gaussianPDFReal_regression_broaden hv hd m m₀ c a p.1 p.2 hSmall
  have hn (μ : ℝ) (v : ℝ≥0) (x : ℝ) := gaussianPDFReal_nonneg μ v x
  change gaussianPDF _ _ _ * gaussianPDF _ _ _ ≤
    ENNReal.ofReal J * (gaussianPDF _ _ _ * gaussianPDF _ _ _)
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (hn _ _ _)]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_mul hJ)

end
end BoseEinstein
