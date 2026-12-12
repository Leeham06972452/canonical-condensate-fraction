import BoseEinstein.LocalCubeMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Poincaré's inequality on the cube with the cube average
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem integral_comp_measurePreserving' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν)
    {G : Y → ℝ} (hG : AEStronglyMeasurable G ν) :
    (∫ x, G (f x) ∂μ) = ∫ x, G x ∂ν := by
  rw [← h.map_eq] at hG ⊢
  exact (integral_map h.measurable.aemeasurable hG).symm

private theorem integral_localIntervalProbability (a : ℝ) {l : ℝ} (hl : 0 < l) (g : ℝ → ℝ) :
    (∫ x, g x ∂localIntervalProbability a l) = l⁻¹ * ∫ x in Icc a (a + l), g x := by
  rw [localIntervalProbability, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hl.le, smul_eq_mul]

private theorem continuous_integrable_localIntervalProbability {f : ℝ → ℝ}
    (hf : Continuous f) (a : ℝ) {l : ℝ} (hl : 0 < l) :
    Integrable f (localIntervalProbability a l) := by
  unfold localIntervalProbability
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).smul_measure
    (ENNReal.inv_ne_top.2 (by simpa using hl))

private theorem continuous_integrable_localCubeProbability {F : Type*} [NormedAddCommGroup F]
    {w : (Fin 3 → ℝ) → F} (hw : Continuous w) (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) :
    Integrable w (localCubeProbability o l) := by
  rw [localCubeProbability_eq o hl]
  exact (hw.continuousOn.integrableOn_compact (isCompact_localClosedCube o l)).smul_measure
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simpa using hl)))

private theorem continuous_integrable_prod_localCubeProbability
    {g : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ} (hg : Continuous g) (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) :
    Integrable g ((localCubeProbability o l).prod (localCubeProbability o l)) := by
  rw [localCubeProbability_eq o hl, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict]
  have hfin : (ENNReal.ofReal l)⁻¹ ^ 3 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simpa using hl))
  apply Integrable.smul_measure _ hfin
  apply Integrable.smul_measure _ hfin
  exact hg.continuousOn.integrableOn_compact
    ((isCompact_localClosedCube o l).prod (isCompact_localClosedCube o l))

private theorem cube_coordinate_diff_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (w : (Fin 3 → ℝ) → F) (hw : ContDiff ℝ 1 w)
    (x : Fin 3 → ℝ) (j : Fin 3) {s t : ℝ}
    (hs : s ∈ Icc (o j) (o j + l)) (ht : t ∈ Icc (o j) (o j + l)) :
    ‖w (Function.update x j t) - w (Function.update x j s)‖ ^ 2 ≤
      l ^ 2 * ∫ r, ‖fderiv ℝ w (Function.update x j r)‖ ^ 2 ∂localIntervalProbability (o j) l := by
  let g (r : ℝ) := w (Function.update x j r)
  let D (r : ℝ) := ‖fderiv ℝ w (Function.update x j r)‖
  let I := Icc (o j) (o j + l)
  let _ := isProbabilityMeasure_localInterval (o j) hl
  have hg : ContDiff ℝ 1 g := hw.comp (contDiff_update 1 x j)
  have hD : Continuous D := (hw.continuous_fderiv (by norm_num)).norm.comp
    (contDiff_update (𝕜 := ℝ) 1 x j).continuous
  have hLine (r : ℝ) : ‖deriv g r‖ ≤ D r := by
    change ‖deriv (w ∘ Function.update x j) r‖ ≤ _
    rw [fderiv_comp_deriv _ (hw.differentiable one_ne_zero).differentiableAt
      (hasDerivAt_update x j r).differentiableAt]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp [D, deriv_update, Pi.norm_single])
  have h := (norm_sub_le_interval_integral_derivative hg hs ht).trans
    (integral_mono_ae ((hg.continuous_deriv (by norm_num)).norm.continuousOn.integrableOn_compact isCompact_Icc)
      (hD.continuousOn.integrableOn_compact isCompact_Icc) (Eventually.of_forall hLine))
  change ‖g t - g s‖ ≤ ∫ r in I, D r at h
  have hNorm : (∫ r in I, D r) = l * ∫ r, D r ∂localIntervalProbability (o j) l := by
    rw [integral_localIntervalProbability _ hl]
    field_simp [hl.ne']
    rfl
  rw [hNorm] at h
  have hSq := sq_integral_le_integral_sq (localIntervalProbability (o j) l)
    (continuous_integrable_localIntervalProbability hD _ hl)
    (continuous_integrable_localIntervalProbability (hD.pow 2) _ hl)
  calc
    _ ≤ (l * ∫ r, D r ∂localIntervalProbability (o j) l) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = l ^ 2 * (∫ r, D r ∂localIntervalProbability (o j) l) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hSq (sq_nonneg l)

set_option maxHeartbeats 1750000 in
/-- The variance under uniform cube measure is bounded by nine times the
square of the side length times the mean squared derivative. -/
theorem integral_cubeProbability_poincare {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (w : (Fin 3 → ℝ) → F) (hw : ContDiff ℝ 1 w) :
    let μ := localCubeProbability o l
    let c := ∫ x, w x ∂μ
    (∫ x, ‖w x - c‖ ^ 2 ∂μ) ≤ 9 * l ^ 2 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
  let μj (j : Fin 3) := localIntervalProbability (o j) l
  let μ := localCubeProbability o l
  let c := ∫ x, w x ∂μ
  let D (x : Fin 3 → ℝ) := ‖fderiv ℝ w x‖ ^ 2
  let path (k : ℕ) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) :=
    if i.val < k then z.1 i else z.2 i
  let line (j : Fin 3) (x : Fin 3 → ℝ) := ∫ r, D (Function.update x j r) ∂μj j
  let delta (j : Fin 3) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    w (path (j.val + 1) z) - w (path j.val z)
  let hProbability (j : Fin 3) : IsProbabilityMeasure (μj j) := isProbabilityMeasure_localInterval (o j) hl
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi μj))
  have hW : Integrable w μ := continuous_integrable_localCubeProbability hw.continuous o hl
  have hD : Continuous D := (hw.continuous_fderiv (by norm_num)).norm.pow 2
  have hDInt : Integrable D μ := continuous_integrable_localCubeProbability hD o hl
  have hPath (k : ℕ) : MeasurePreserving (path k) (μ.prod μ) μ :=
    measurePreserving_coordinate_choice μj (fun j ↦ j.val < k)
  have hR (j : Fin 3) :
      MeasurePreserving (fun z : (Fin 3 → ℝ) × ℝ ↦ Function.update z.1 j z.2) (μ.prod (μj j)) μ :=
    measurePreserving_coordinate_resample μj j
  have hLineProd (j : Fin 3) :
      Integrable (fun z : (Fin 3 → ℝ) × ℝ ↦ D (Function.update z.1 j z.2)) (μ.prod (μj j)) :=
    (hR j).integrable_comp_of_integrable hDInt
  have hLineInt (j : Fin 3) : Integrable (line j) μ := (hLineProd j).integral_prod_left
  have hLine (j : Fin 3) : (∫ z, line j (path j.val z) ∂μ.prod μ) = ∫ x, D x ∂μ := by
    calc
      _ = ∫ x, line j x ∂μ := integral_comp_measurePreserving' (hPath j.val) (hLineInt j).aestronglyMeasurable
      _ = ∫ z : (Fin 3 → ℝ) × ℝ, D (Function.update z.1 j z.2) ∂μ.prod (μj j) :=
        (integral_prod _ (hLineProd j)).symm
      _ = _ := integral_comp_measurePreserving' (hR j) hDInt.aestronglyMeasurable
  have hQ : ∀ᵐ x ∂μ, x ∈ localClosedCube o l := by
    change ∀ᵐ x ∂localCubeProbability o l, x ∈ localClosedCube o l
    rw [localCubeProbability_eq o hl]
    exact Measure.ae_smul_measure
      (ae_restrict_mem (isCompact_localClosedCube o l).measurableSet) _
  have hx : ∀ᵐ z ∂μ.prod μ, z.1 ∈ localClosedCube o l :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hQ
  have hy : ∀ᵐ z ∂μ.prod μ, z.2 ∈ localClosedCube o l :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hQ
  have hUpdate (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (j : Fin 3) :
      Function.update (path j.val z) j (z.1 j) = path (j.val + 1) z := by
    funext i
    by_cases hij : i = j
    · subst i
      simp [path]
    · have hVal : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have hi : i.val < j.val + 1 ↔ i.val < j.val := by omega
      simp [path, Function.update_of_ne hij, hi]
  have hSame (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (j : Fin 3) :
      Function.update (path j.val z) j (z.2 j) = path j.val z := by
    rw [show z.2 j = path j.val z j by simp [path], Function.update_eq_self]
  have hPath0 (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : path 0 z = z.2 := by
    funext i
    simp [path]
  have hPath3 (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : path 3 z = z.1 := by
    funext i
    exact ite_eq_left i.isLt
  have hPoint : ∀ᵐ z ∂μ.prod μ, ‖w z.1 - w z.2‖ ^ 2 ≤
      3 * (l ^ 2 * line 0 (path 0 z) + l ^ 2 * line 1 (path 1 z) + l ^ 2 * line 2 (path 2 z)) := by
    filter_upwards [hx, hy] with z hzx hzy
    have hDelta (j : Fin 3) : ‖delta j z‖ ^ 2 ≤ l ^ 2 * line j (path j.val z) := by
      have h := cube_coordinate_diff_sq_le o hl w hw (path j.val z) j (hzy j (mem_univ j)) (hzx j (mem_univ j))
      rwa [hUpdate z j, hSame z j] at h
    have hTel : w z.1 - w z.2 = delta 0 z + delta 1 z + delta 2 z := by
      change w z.1 - w z.2 = (w (path 1 z) - w (path 0 z)) +
        (w (path 2 z) - w (path 1 z)) + (w (path 3 z) - w (path 2 z))
      rw [hPath0, hPath3]
      abel
    have hTri : ‖w z.1 - w z.2‖ ≤ ‖delta 0 z‖ + ‖delta 1 z‖ + ‖delta 2 z‖ := by
      rw [hTel]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc
      _ ≤ (‖delta 0 z‖ + ‖delta 1 z‖ + ‖delta 2 z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hTri 2
      _ ≤ 3 * (‖delta 0 z‖ ^ 2 + ‖delta 1 z‖ ^ 2 + ‖delta 2 z‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖delta 0 z‖ - ‖delta 1 z‖),
          sq_nonneg (‖delta 0 z‖ - ‖delta 2 z‖), sq_nonneg (‖delta 1 z‖ - ‖delta 2 z‖)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hDelta 0) (hDelta 1)) (hDelta 2)) (by norm_num)
  have hZInt : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ‖w z.1 - w z.2‖ ^ 2) (μ.prod μ) :=
    continuous_integrable_prod_localCubeProbability
      (((hw.continuous.comp continuous_fst).sub (hw.continuous.comp continuous_snd)).norm.pow 2) o hl
  let term (j : Fin 3) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) := l ^ 2 * line j (path j.val z)
  have hTerm (j : Fin 3) : Integrable (term j) (μ.prod μ) :=
    ((hPath j.val).integrable_comp_of_integrable (hLineInt j)).const_mul (l ^ 2)
  have hSum1 : Integrable (fun z ↦ term 0 z + term 1 z) (μ.prod μ) := (hTerm 0).add (hTerm 1)
  have hSum2 : Integrable (fun z ↦ term 0 z + term 1 z + term 2 z) (μ.prod μ) := hSum1.add (hTerm 2)
  have hIntegrated := integral_mono_ae hZInt (hSum2.const_mul 3) hPoint
  change (∫ z, ‖w z.1 - w z.2‖ ^ 2 ∂μ.prod μ) ≤
    ∫ z, 3 * (term 0 z + term 1 z + term 2 z) ∂μ.prod μ at hIntegrated
  rw [integral_const_mul, integral_add hSum1 (hTerm 2), integral_add (hTerm 0) (hTerm 1)] at hIntegrated
  have hTermEq (j : Fin 3) : (∫ z, term j z ∂μ.prod μ) = l ^ 2 * ∫ x, D x ∂μ := by
    dsimp only [term]
    rw [integral_const_mul, hLine]
  simp only [hTermEq] at hIntegrated
  have hCentered (x : Fin 3 → ℝ) : ‖w x - c‖ ^ 2 ≤ ∫ y, ‖w x - w y‖ ^ 2 ∂μ := by
    let f (y : Fin 3 → ℝ) := ‖w x - w y‖
    have hf : Continuous f := (continuous_const.sub hw.continuous).norm
    have hSub : (∫ y, w x - w y ∂μ) = w x - c := by
      rw [integral_sub (integrable_const (w x)) hW, integral_const, probReal_univ, one_smul]
    have hn : ‖w x - c‖ ≤ ∫ y, f y ∂μ := hSub ▸ norm_integral_le_integral_norm (fun y ↦ w x - w y)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (sq_integral_le_integral_sq μ
      (continuous_integrable_localCubeProbability hf o hl)
      (continuous_integrable_localCubeProbability (hf.pow 2) o hl))
  have hCenterInt : Integrable (fun x ↦ ‖w x - c‖ ^ 2) μ :=
    continuous_integrable_localCubeProbability ((hw.continuous.sub continuous_const).norm.pow 2) o hl
  change (∫ x, ‖w x - c‖ ^ 2 ∂μ) ≤ 9 * l ^ 2 * ∫ x, D x ∂μ
  calc
    _ ≤ ∫ x, ∫ y, ‖w x - w y‖ ^ 2 ∂μ ∂μ :=
      integral_mono_ae hCenterInt hZInt.integral_prod_left (Eventually.of_forall hCentered)
    _ = _ := (integral_prod _ hZInt).symm
    _ ≤ _ := hIntegrated.trans_eq (by ring)

theorem integral_localClosedCube_poincare {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (w : (Fin 3 → ℝ) → F) (hw : ContDiff ℝ 1 w) :
    let c := ∫ x, w x ∂localCubeProbability o l
    (∫ x in localClosedCube o l, ‖w x - c‖ ^ 2) ≤
      9 * l ^ 2 * ∫ x in localClosedCube o l, ‖fderiv ℝ w x‖ ^ 2 := by
  let c := ∫ x, w x ∂localCubeProbability o l
  have h := integral_cubeProbability_poincare o hl w hw
  change (∫ x, ‖w x - c‖ ^ 2 ∂localCubeProbability o l) ≤
    9 * l ^ 2 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂localCubeProbability o l at h
  rw [integral_localCubeProbability o hl, integral_localCubeProbability o hl, smul_eq_mul, smul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ (inv_pos.2 (pow_pos hl 3))).1
  nlinarith only [h]

end
end BoseEinstein
