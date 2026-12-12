import BoseEinstein.EuclideanHeatConvolution
import OAI.Analysis.HardSphere.Bridges.BridgeResidual

/-!
# The difference of two positions on a pinned bridge

The variance of a difference at separation \(d\) is \(d(1-d)\) in
normalized time. The three independent coordinates give a cubic
small-ball estimate when the two times stay separated around the cycle.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

private theorem normalizedBridgeDifference_hasLaw (s u : Time) (hsu : s ≤ u) :
    HasLaw (fun β : C(Time, ℝ) ↦ β u - β s)
      (gaussianReal 0 (Real.toNNReal (((u : ℝ) - (s : ℝ)) * (1 - ((u : ℝ) - (s : ℝ)))))) bridgeLaw := by
  let c : Fin 2 → ℝ := ![1, -1]
  let t : Fin 2 → Time := ![u, s]
  have h : HasLaw (fun ω ↦ bridge ω u - bridge ω s)
      (gaussianReal 0 (Real.toNNReal (((u : ℝ) - (s : ℝ)) * (1 - ((u : ℝ) - (s : ℝ)))))) law := by
    have he (ω : Noise) : (∑ i : Fin 2, c i * bridge ω (t i)) = bridge ω u - bridge ω s := by
      simp [c, t, Fin.sum_univ_two, sub_eq_add_neg]
    have hu : (s : ℝ) ≤ u := hsu
    have hv : (∑ i : Fin 2, ∑ j : Fin 2, c i * c j *
        (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ))) =
        ((u : ℝ) - (s : ℝ)) * (1 - ((u : ℝ) - (s : ℝ))) := by
      simp [c, t, Fin.sum_univ_two, min_eq_right hu, min_eq_left hu]
      ring
    have hp := bridge_projection_law c t
    simp_rw [he, hv] at hp
    exact hp
  let F (β : C(Time, ℝ)) := β u - β s
  have hF : Measurable F := (continuous_eval_const u).measurable.sub (continuous_eval_const s).measurable
  refine ⟨hF.aemeasurable, ?_⟩
  rw [bridgeLaw, Measure.map_map hF measurable_bridge]
  exact h.map_eq

/-- The variance of the physical increment of a bridge across normalized time difference \(d\). -/
def scaledBridgeDifferenceVariance (t d : ℝ) : ℝ≥0 :=
  (2 * t * (d * (1 - d))).toNNReal

theorem scaledBridgeDifference_hasLaw {t : ℝ} (ht : 0 ≤ t) (s u : Time) (hsu : s ≤ u) :
    HasLaw (fun β : C(Time, ℝ) ↦ Real.sqrt (2 * t) * (β u - β s))
      (gaussianReal 0 (scaledBridgeDifferenceVariance t ((u : ℝ) - (s : ℝ)))) bridgeLaw := by
  have h := gaussianReal_const_mul (normalizedBridgeDifference_hasLaw s u hsu) (Real.sqrt (2 * t))
  have hv (d : ℝ) : (NNReal.mk ((Real.sqrt (2 * t)) ^ 2) (sq_nonneg _)) * (d * (1 - d)).toNNReal =
      scaledBridgeDifferenceVariance t d := by
    apply Subtype.ext
    change (Real.sqrt (2 * t)) ^ 2 * ((d * (1 - d)).toNNReal : ℝ) =
      ((2 * t * (d * (1 - d))).toNNReal : ℝ)
    rw [Real.sq_sqrt (by positivity), Real.toNNReal_mul (by positivity : 0 ≤ 2 * t),
      NNReal.coe_mul, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * t)]
  simpa only [mul_zero, hv] using h

theorem scaledBridgeDifferenceVariance_pos {t : ℝ} (ht : 0 < t) {d : ℝ} (h₀ : 0 < d) (h₁ : d < 1) :
    0 < scaledBridgeDifferenceVariance t d :=
  Real.toNNReal_pos.mpr (mul_pos (mul_pos (by norm_num) ht) (mul_pos h₀ (sub_pos.mpr h₁)))

private theorem gaussianReal_measure_Icc_le {v : ℝ≥0} (hv : 0 < v) {δ : ℝ} :
    gaussianReal 0 v (Icc (-δ) δ) ≤ ENNReal.ofReal
      (2 * δ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) := by
  let C := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hD (x : ℝ) : gaussianPDF 0 v x ≤ ENNReal.ofReal C := by
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal, sub_zero]
    exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  rw [gaussianReal_of_var_ne_zero 0 hv.ne', withDensity_apply _ measurableSet_Icc]
  calc
    _ ≤ ∫⁻ _ : ℝ in Icc (-δ) δ, ENNReal.ofReal C := lintegral_mono hD
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul hC]
      congr 1
      ring

/-- The probability that every coordinate of the bridge difference lies
in the same interval about zero. -/
theorem scaledBridgeDifference_cube_le {t : ℝ} (ht : 0 < t) (s u : Time)
    (hsu : s ≤ u) (h₀ : (s : ℝ) < u) (h₁ : (u : ℝ) - (s : ℝ) < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi (fun _ : Fin 3 ↦ bridgeLaw))
        {β | ∀ j : Fin 3, |Real.sqrt (2 * t) * (β j u - β j s)| ≤ δ} ≤
      ENNReal.ofReal ((2 * δ *
        (Real.sqrt (2 * Real.pi * (scaledBridgeDifferenceVariance t ((u : ℝ) - (s : ℝ)) : ℝ)))⁻¹) ^ 3) := by
  let μ := Measure.pi (fun _ : Fin 3 ↦ bridgeLaw)
  let v := scaledBridgeDifferenceVariance t ((u : ℝ) - (s : ℝ))
  let D (β : C(Time, ℝ)) := Real.sqrt (2 * t) * (β u - β s)
  let P := univ.pi (fun _ : Fin 3 ↦ Icc (-δ) δ)
  let B := (2 * δ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) hδ) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hv : 0 < v := scaledBridgeDifferenceVariance_pos ht (sub_pos.mpr h₀) h₁
  have h := scaledBridgeDifference_hasLaw ht.le s u hsu
  have hD : Measurable D :=
    ((continuous_eval_const u).measurable.sub (continuous_eval_const s).measurable).const_mul _
  have hDM : bridgeLaw.map D = gaussianReal 0 v := h.map_eq
  let F (β : Fin 3 → C(Time, ℝ)) (j : Fin 3) := D (β j)
  have hF : Measurable F := measurable_pi_iff.mpr (fun j ↦ hD.comp (measurable_pi_apply j))
  have hMap : μ.map F = Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 v) := by
    change (Measure.pi (fun _ : Fin 3 ↦ bridgeLaw)).map F = _
    rw [Measure.pi_map_pi (f := fun _ ↦ D) (fun _ ↦ hD.aemeasurable)]
    simp only [hDM]
  have hP : MeasurableSet P := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)
  have hE : F ⁻¹' P = {β | ∀ j : Fin 3, |Real.sqrt (2 * t) * (β j u - β j s)| ≤ δ} := by
    ext β
    simp only [F, D, P, mem_preimage, mem_univ_pi, mem_Icc, mem_ofPred_eq, abs_le]
  calc
    _ = (μ.map F) P := by rw [Measure.map_apply hF hP, hE]
    _ = ∏ _j : Fin 3, gaussianReal 0 v (Icc (-δ) δ) := by
      rw [hMap]
      exact Measure.pi_pi (μ := fun _ : Fin 3 ↦ gaussianReal 0 v) (fun _ ↦ Icc (-δ) δ)
    _ ≤ ∏ _j : Fin 3, ENNReal.ofReal B :=
      Finset.prod_le_prod (fun _ _ ↦ gaussianReal_measure_Icc_le hv)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hB]

end
end BoseEinstein
