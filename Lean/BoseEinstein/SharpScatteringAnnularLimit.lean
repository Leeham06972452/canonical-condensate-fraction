import BoseEinstein.SharpLocalScatteringLimit

/-!
# The shrinking-shell limit of the coherent lower bound
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- The local observable liminf and the energy bound give the first
limit for each radius while the radius is kept fixed. -/
theorem coherentIsolationWeight_le_of_energy_limit {ι Ω : Type*} [MeasurableSpace Ω]
    {f : Filter ι} [NeBot f] (μ : Measure Ω) (φ : Ω → Position → ℂ) (ν : Measure Position)
    (r : ℝ) {κ F C : ℝ} (hκ : 0 < κ) (A E δ : ι → ℝ)
    (hA : (∫⁻ ω, coherentIsolationWeight ν r (φ ω) ∂μ) ≤ liminf (fun i ↦ ENNReal.ofReal (A i)) f)
    (hE : Tendsto E f (𝓝 F)) (hδ : Tendsto δ f (𝓝 (C * r)))
    (hIneq : ∀ᶠ i in f, κ * A i - δ i ≤ E i) :
    (∫⁻ ω, coherentIsolationWeight ν r (φ ω) ∂μ) ≤ ENNReal.ofReal ((F + C * r) / κ) := by
  have hUpper : Tendsto (fun i ↦ ENNReal.ofReal ((E i + δ i) / κ)) f (𝓝 (ENNReal.ofReal ((F + C * r) / κ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hE.add hδ).div_const κ)
  rw [← hUpper.liminf_eq]
  refine hA.trans (liminf_le_liminf (hIneq.mono fun i hi ↦ ENNReal.ofReal_le_ofReal ?_))
  apply (le_div_iff₀ hκ).2
  rw [mul_comm _ κ]
  exact sub_le_iff_le_add.mp hi

/-- Once the first limit supplies the fixed-radius scattering estimates,
the shell replacement loss vanishes and the fourth moment is finite. -/
theorem quarticExpectation_le_of_coherentAnnularBounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (φ : Ω → Position → ℂ) {ν : ℕ → Measure Position}
    [∀ n, IsProbabilityMeasure (ν n)] {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hSupp : ∀ n, ∀ᵐ x ∂ν n, x ∈ closedBall (0 : Position) (r n))
    (hCont : ∀ᵐ ω ∂μ, Continuous (φ ω))
    (hMeas : Measurable (fun p : Ω × Position ↦ φ p.1 p.2))
    {κ F C : ℝ} (hκ : 0 < κ) (hF : 0 ≤ F)
    (hBound : ∀ n, (∫⁻ ω, coherentIsolationWeight (ν n) (r n) (φ ω) ∂μ) ≤
      ENNReal.ofReal ((F + C * r n) / κ)) :
    Integrable (fun ω ↦ ‖φ ω 0‖ ^ 4) μ ∧ κ * (∫ ω, ‖φ ω 0‖ ^ 4 ∂μ) ≤ F := by
  let A (n : ℕ) := ∫⁻ ω, coherentIsolationWeight (ν n) (r n) (φ ω) ∂μ
  have hA (n : ℕ) : AEMeasurable (fun ω ↦ coherentIsolationWeight (ν n) (r n) (φ ω)) μ :=
    (measurable_coherentIsolationWeight (ν n) (r n) hMeas).aemeasurable
  have hLim : Tendsto (fun n ↦ ENNReal.ofReal ((F + C * r n) / κ)) atTop (𝓝 (ENNReal.ofReal (F / κ))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.add (hr.const_mul C)).div_const κ)
  have hFatou := lintegral_quartic_le_liminf_coherentIsolationWeight μ φ hr hSupp hCont hA
  have hLiminf : liminf A atTop ≤ ENNReal.ofReal (F / κ) := by
    rw [← hLim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hBound)
  have hQ := hFatou.trans hLiminf
  have hMeas₄ : Measurable (fun ω ↦ ‖φ ω 0‖ ^ 4) :=
    (hMeas.comp (measurable_id.prodMk measurable_const)).norm.pow_const 4
  have hNonneg (ω : Ω) : 0 ≤ ‖φ ω 0‖ ^ 4 := by positivity
  refine ⟨?_, ?_⟩
  · refine ⟨hMeas₄.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal (hNonneg _)]
    exact hQ.trans_lt ENNReal.ofReal_lt_top
  · have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hNonneg) hMeas₄.aestronglyMeasurable,
      ENNReal.toReal_ofReal (div_nonneg hF hκ.le)] at hReal
    simpa only [mul_comm κ] using (le_div_iff₀ hκ).mp hReal

/-- Removing the kinetic reserve and taking the comparison scattering
length to the physical one gives the unattenuated quartic lower bound. -/
theorem quarticExpectation_le_of_scatteringCoefficientBounds {Q F : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, (1 - ε) ^ 2 * θ * Q ≤ F) : Q ≤ F := by
  by_contra! hF
  by_cases hQ₀ : Q = 0
  · have h₀ := h (1 / 2) (by norm_num) (1 / 2) (by norm_num)
    simp only [hQ₀, mul_zero] at h₀ hF
    exact (not_lt_of_ge h₀) hF
  have hQ' := hQ.lt_of_ne (Ne.symm hQ₀)
  have hR : F / Q < 1 := (div_lt_one hQ').mpr hF
  obtain ⟨κ, hκ, hκ₁⟩ := exists_between (max_lt zero_lt_one hR)
  have hκ₀ := (le_max_left 0 (F / Q)).trans_lt hκ
  let ε := (1 - κ) / 4
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [ε]; linarith only [hκ₁],
    by dsimp only [ε]; linarith only [hκ₀]⟩
  have hθ : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hε.2], by linarith only [hε.1]⟩
  have hκe : κ ≤ (1 - ε) ^ 2 * (1 - ε) := by
    have hpos := mul_nonneg (sq_nonneg ε) (show 0 ≤ 3 - ε by linarith only [hε.2])
    have hEq : κ = 1 - 4 * ε := by dsimp only [ε]; ring
    nlinarith only [hpos, hEq, hε.1]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hκe hQ).trans (h ε hε (1 - ε) hθ)))
    ((div_lt_iff₀ hQ').mp ((le_max_right 0 (F / Q)).trans_lt hκ))

end
end BoseEinstein
