import BoseEinstein.ScatteringTrialBoundedSmoothing
import BoseEinstein.ScatteringTrialPhysicalCosts

/-!
# Costs of the smooth bounded-potential approximants

The exact periodized potential is used for every approximation. The
bounded derivative and the range of the factor dominate both costs.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-- Smooth bounded-potential trials approach the exact periodic pair
energy. Their integrated gradient tends to the exact first moment. -/
theorem tendsto_boundedScatteringTrialApprox_costs (L : SideLength) (w : BoundedRepulsion) {C R : ℝ}
    (hV : ∀ t, w.radialValue t ∈ Icc (0 : ℝ) C) (hwR : w.range ≤ R) (hFits : R < L.val / 2) :
    let f := boundedScatteringTrialRadialApprox w.measurable_radialValue hV (w.range_pos.trans_le hwR)
    let g (k : ℕ) := scatteringTrialPeriodicGradient L (f k)
    let a := boundedRadialScatteringLength w.radialValue w.range
    Tendsto (fun k ↦ ∫ x : Torus L, rescaledKineticCoefficient * g k x ^ 2 +
      w.periodize L x / 2 * scatteringTrialPeriodicPair L (f k) x ^ 2) atTop (𝓝 (a / (1 - a / R))) ∧
    Tendsto (fun k ↦ ∫ x : Torus L, g k x) atTop
      (𝓝 (∫ x : Torus L, scatteringTrialPeriodicGradient L (boundedScatteringRadialCutoff w.radialValue R) x)) := by
  let hR := w.range_pos.trans_le hwR
  let hSupp (t : ℝ) (ht : w.range < t) := w.radialValue_eq_zero_of_range_lt ht
  let f := boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR
  let g (k : ℕ) := scatteringTrialPeriodicGradient L (f k)
  let fLimit := boundedScatteringRadialCutoff w.radialValue R
  let gLimit := scatteringTrialPeriodicGradient L fLimit
  let A (t : Torus L) := w.periodize L t
  let F (k : ℕ) (x : Torus L) := rescaledKineticCoefficient * g k x ^ 2 +
    A x / 2 * scatteringTrialPeriodicPair L (f k) x ^ 2
  let G (x : Torus L) := rescaledKineticCoefficient * gLimit x ^ 2 + A x / 2 * scatteringTrialPeriodicPair L fLimit x ^ 2
  have hA (x : Torus L) : A x ∈ Icc (0 : ℝ) C := by
    change w.periodize L x ∈ _
    rw [w.periodize_eq_radial_torusDistance L (hwR.trans_lt hFits)]
    exact hV _
  have hAMeas : Measurable A := by
    have heq : A = scatteringTrialPeriodicPair L w.radialValue := by
      funext x
      exact w.periodize_eq_radial_torusDistance L (hwR.trans_lt hFits) x
    exact heq.symm ▸ measurable_scatteringTrialPeriodicPair L w.measurable_radialValue
  obtain ⟨B, hB₀, hB⟩ := exists_boundedScatteringTrialRadialApprox_deriv_bound w.measurable_radialValue hV hR
  have hgEq (k : ℕ) (x : Torus L) : g k x = scatteringTrialPeriodicPair L (deriv (f k)) x :=
    boundedScatteringTrialApprox_periodicGradient L w.measurable_radialValue hV hR hFits k x
  have hgM (k : ℕ) : Measurable (g k) := (funext (hgEq k)).symm ▸
    measurable_scatteringTrialPeriodicPair L (measurable_deriv (f k))
  have hgB (k : ℕ) (x : Torus L) : ‖g k x‖ ≤ B := by rw [hgEq]; exact hB k _
  have hfM (k : ℕ) := measurable_scatteringTrialPeriodicPair L
    (contDiff_boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR k).continuous.measurable
  have hfB (k : ℕ) (x : Torus L) : ‖scatteringTrialPeriodicPair L (f k) x‖ ≤ 1 := by
    have h := (boundedScatteringTrialApproxProfile L w.measurable_radialValue hV hR hFits k).range x
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hT : ∀ᵐ x : Torus L, Tendsto (fun k ↦ g k x) atTop (𝓝 (gLimit x)) :=
    ae_tendsto_boundedScatteringTrialApprox_periodicGradient L w.measurable_radialValue hV
      w.range_pos hSupp hwR hFits
  have hGT : ∀ᵐ x : Torus L, Tendsto (fun k ↦ F k x) atTop (𝓝 (G x)) := by
    filter_upwards [hT] with x hx
    have hF := tendsto_boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR
      w.range_pos hSupp hwR (Real.sqrt_nonneg _ : 0 ≤ torusDistance L x 0)
    exact ((hx.pow 2).const_mul rescaledKineticCoefficient).add ((hF.pow 2).const_mul (A x / 2))
  have hFM (k : ℕ) : AEStronglyMeasurable (F k) (volume : Measure (Torus L)) :=
    (((hgM k).pow_const 2).const_mul rescaledKineticCoefficient |>.add
      ((hAMeas.div_const 2).mul ((hfM k).pow_const 2))).aestronglyMeasurable
  have hF₀ (k : ℕ) (x : Torus L) : 0 ≤ F k x := add_nonneg
    (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))
    (mul_nonneg (div_nonneg (hA x).1 (by norm_num)) (sq_nonneg _))
  let M := rescaledKineticCoefficient * B ^ 2 + C / 2
  have hFB (k : ℕ) (x : Torus L) : ‖F k x‖ ≤ M := by
    rw [Real.norm_of_nonneg (hF₀ k x)]
    change _ + _ ≤ _ + _
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ rescaledKineticCoefficient_pos.le
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hgB k x) 2
    · have hv : scatteringTrialPeriodicPair L (f k) x ^ 2 ≤ 1 := by
        simpa only [Real.norm_eq_abs, sq_abs, one_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (hfB k x) 2
      exact (mul_le_of_le_one_right (div_nonneg (hA x).1 (by norm_num)) hv).trans
        (div_le_div_of_nonneg_right (hA x).2 (by norm_num))
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ ↦ M) hFM (integrable_const M)
    (fun k ↦ Eventually.of_forall (hFB k)) hGT
  have hGI : Integrable G (volume : Measure (Torus L)) := by
    refine (integrable_const M).mono' (aestronglyMeasurable_of_tendsto_ae atTop hFM hGT) ?_
    exact hGT.mono (fun x hx ↦ le_of_tendsto hx.norm (Eventually.of_forall fun k ↦ hFB k x))
  have hG₀ (x : Torus L) : 0 ≤ G x := add_nonneg
    (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))
    (mul_nonneg (div_nonneg (hA x).1 (by norm_num)) (sq_nonneg _))
  obtain ⟨hE, _⟩ := boundedScatteringTrial_periodicMasses L w hwR hFits
  have hIntE : (∫ x : Torus L, G x) = boundedRadialScatteringLength w.radialValue w.range /
      (1 - boundedRadialScatteringLength w.radialValue w.range / R) := by
    change (∫⁻ x, ENNReal.ofReal (G x)) = _ at hE
    rw [← ofReal_integral_eq_lintegral_ofReal hGI (Eventually.of_forall hG₀)] at hE
    have ha := boundedRadialScatteringLength_nonneg_lt w.measurable_radialValue hV w.range_pos
    have hDen : 0 < 1 - boundedRadialScatteringLength w.radialValue w.range / R :=
      sub_pos.2 ((div_lt_one hR).2 (ha.2.trans_le hwR))
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hG₀) (div_nonneg ha.1 hDen.le)).1 hE
  exact ⟨hIntE ▸ hDCT, tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun k ↦ (hgM k).aestronglyMeasurable) (integrable_const B) (fun k ↦ Eventually.of_forall (hgB k)) hT⟩

end
end BoseEinstein
