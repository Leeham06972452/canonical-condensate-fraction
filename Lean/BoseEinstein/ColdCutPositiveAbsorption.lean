import BoseEinstein.SparseFieldTimeCut
import BoseEinstein.SparseFieldPressure

/-! # Closing the positive canonical cut tilt in every particle sector -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
open private integrable_staticField_exp from BoseEinstein.SparseFieldPressure

noncomputable section

set_option maxHeartbeats 1300000 in
/-- The physical time-cut moment follows by absorbing the positive tilt cost against the
thin-field estimate in the sector of largest weighted cut moment. -/
theorem canonicalCut_shiftedExp_le_of_positiveTilt {ι : Type*} [Fintype ι] (canonical : ι)
    (b : ι → Box) (v : Interaction) (T : Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) v T)
    (ψ : (i : ι) → Torus (b i).side → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (hψ₀ : ∀ i x, 0 ≤ ψ i x) (P : ι → ℝ) (hP : ∀ i x, ψ i x ≤ P i)
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) (hq₁ : ∀ i, q i ≤ 1) (hCanonical : q canonical = 1)
    {t C r κ mass : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hCoeff : C * r ^ 2 * (T.val * t + κ * t ^ 2 / r ^ 2) ≤ 1 / 2) (energy : ι → ℝ)
    (hThin : ∀ i, staticFieldTiltedMean (canonicalCutLaw (b i) v T) (cutFieldSum (b i) (ψ i)) t ≤
      C * (mass + r ^ 2 * energy i))
    (hTilt : ∀ i, energy i ≤
      -T.val * Real.log (q i * staticFieldPartitionRatio (canonicalCutLaw (b i) v T)
        (cutFieldSum (b i) (ψ i)) t) + (T.val * t + κ * t ^ 2 / r ^ 2) *
          staticFieldTiltedMean (canonicalCutLaw (b i) v T) (cutFieldSum (b i) (ψ i)) t)
    (i : ι) :
    ENNReal.ofReal (q i) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b i) (ψ i) X)) ∂canonicalCutLaw (b i) v T) ≤
      ENNReal.ofReal (Real.exp (t * (2 * C * mass))) := by
  let μ (i : ι) := canonicalCutLaw (b i) v T
  let S (i : ι) := cutFieldSum (b i) (ψ i)
  let M (i : ι) := staticFieldTiltedMean (μ i) (S i) t
  let Z (i : ι) := staticFieldPartitionRatio (μ i) (S i) t
  let L (i : ι) := Real.log (q i * Z i)
  let cost := T.val * t + κ * t ^ 2 / r ^ 2
  let hLoop (i : ι) : IsProbabilityMeasure (canonicalLoopMeasure (b i) v T) :=
    isProbabilityMeasure_canonicalLoopMeasure (b i) v T (hZ i)
  let hCut (i : ι) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_canonicalCutConfiguration (b i)).aemeasurable).2 (hLoop i)
  have hS (i : ι) : Measurable (S i) := measurable_cutFieldSum (b i) (hψ i)
  have hS₀ (i : ι) (X : Configuration (b i)) : 0 ≤ S i X :=
    Finset.sum_nonneg (fun j _ ↦ hψ₀ i (X j))
  have hBound (i : ι) (X : Configuration (b i)) : |S i X| ≤ (b i).particles * P i := by
    rw [abs_of_nonneg (hS₀ i X)]
    calc
      _ ≤ ∑ _ : Fin (b i).particles, P i := Finset.sum_le_sum (fun j _ ↦ hP i (X j))
      _ = _ := by simp [nsmul_eq_mul]
  have hZ₀ (j : ι) : 0 < Z j := staticFieldPartitionRatio_pos (μ j) (hS j) (hBound j) t
  have hM₀ (j : ι) : 0 ≤ M j :=
    div_nonneg (integral_nonneg (fun X ↦ mul_nonneg (hS₀ j X) (Real.exp_nonneg _))) (hZ₀ j).le
  have hLog (j : ι) : L j ≤ t * M j := by
    rw [show L j = Real.log (q j * Z j) from rfl, Real.log_mul (hq j).ne' (hZ₀ j).ne']
    exact (add_le_of_nonpos_left (Real.log_nonpos (hq j).le (hq₁ j))).trans
      (staticFieldPartitionRatio_log_bounds (μ j) (hS j) (hBound j) t).2
  have hTop : 0 ≤ L canonical := by
    rw [show L canonical = Real.log (q canonical * Z canonical) from rfl, hCanonical, one_mul]
    exact (mul_nonneg ht (integral_nonneg (hS₀ canonical))).trans
      (staticFieldPartitionRatio_log_bounds (μ canonical) (hS canonical) (hBound canonical) t).1
  let _ : Nonempty ι := ⟨canonical⟩
  obtain ⟨j, _, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) L Finset.univ_nonempty
  have hLj : 0 ≤ L j := hTop.trans (hMax canonical (Finset.mem_univ _))
  have hE : energy j ≤ cost * M j := (hTilt j).trans
    (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr T.property.le) hLj))
  have hAb : M j ≤ C * mass + (C * r ^ 2 * cost) * M j := by
    calc
      _ ≤ C * (mass + r ^ 2 * energy j) := hThin j
      _ ≤ C * (mass + r ^ 2 * (cost * M j)) := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hE (sq_nonneg r)) mass) hC
      _ = _ := by ring
  have hDensity : M j ≤ 2 * C * mass := by
    have h := mul_le_mul_of_nonneg_right hCoeff (hM₀ j)
    change (C * r ^ 2 * cost) * M j ≤ (1 / 2) * M j at h
    linarith only [hAb, h]
  have hFinal : L i ≤ t * (2 * C * mass) :=
    (hMax i (Finset.mem_univ _)).trans ((hLog j).trans (mul_le_mul_of_nonneg_left hDensity ht))
  change ENNReal.ofReal (q i) * (∫⁻ X, ENNReal.ofReal (Real.exp (t * S i X)) ∂μ i) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_staticField_exp (μ i) (hS i) (hBound i) t)
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), ← ENNReal.ofReal_mul (hq i).le]
  apply ENNReal.ofReal_le_ofReal
  change q i * Z i ≤ _
  rw [← Real.exp_log (mul_pos (hq i) (hZ₀ i))]
  exact Real.exp_le_exp.mpr hFinal

end
end BoseEinstein
