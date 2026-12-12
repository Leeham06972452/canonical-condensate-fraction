import BoseEinstein.VacancyMeshTraceIdentity
import BoseEinstein.HardSphereVacancyRatio
import BoseEinstein.VacancyMeshGeometry

/-!
# The mean number of hard-sphere vacancies

The cutoff trials bound each finite-mesh trace. Continuity of the
paths passes the bound to the continuous vacancy event. Summing the
spectral inequalities gives the extensive mean vacancy bound.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
noncomputable section
universe u

set_option maxHeartbeats 1200000 in
/-- A separated grid with positive spare capacity has a quantitative
mean vacancy bound in the physical closed-path law. -/
theorem exists_hardSphere_vacancyMean_ge :
    ∃ C > (0 : ℝ), ∀ {I : Type u} [Fintype I] (b : Box) (a : {a : ℝ // 0 < a})
      (_ : 6 * a.val < b.side.val) (T : Temperature) (z : I → Torus b.side)
      (_ : ∀ i k, i ≠ k → 10 * a.val ≤ torusDistance b.side (z i) (z k))
      (_ : 0 < interactionPartitionFunction b (.hardSphere a) T)
      (W : ℝ) (_ : 0 < W) (_ : W ≤ (Fintype.card I : ℝ) - b.particles),
      ENNReal.ofReal (W * Real.exp (-((C / a.val ^ 2 * b.particles) / W) / T.val)) ≤
        ∫⁻ p, vacantSiteCount b (T.val⁻¹ / 2) (2 * a.val) z p ∂canonicalLoopMeasure b (.hardSphere a) T := by
  obtain ⟨C, hC, hD⟩ := exists_sum_radialVacancyEigenError_le.{u}
  refine ⟨C, hC, ?_⟩
  intro I _ b a hL T z hSep hZ W hW hMass
  let t := T.val⁻¹ / 2
  let r := 17 * a.val / 8
  let E := hardSphereEigenenergy b a
  let M (i : I) := radialVacancyEigenMass b a (z i)
  let F (i : I) := radialVacancyEigenError b a hL (z i)
  let μ := permutationLoopMeasure b (.hardSphere a) t
  let Z := ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T)
  let U (i : I) := vacantSiteEvent b t (2 * a.val) (z i)
  let Q (i : I) := (μ (U i)).toReal
  let D := C / a.val ^ 2 * b.particles
  let A := W * Real.exp (-(D / W) / T.val)
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hr₀ : 2 * a.val < r := by dsimp only [r]; linarith [a.property]
  have hr₁ : r ≤ 9 * a.val / 4 := by dsimp only [r]; linarith [a.property]
  have hμ : μ univ = Z := (permutationLoopMeasure_univ b (.hardSphere a) ht).trans
    (congrArg ENNReal.ofReal (interactionPartitionFunction_eq_symmetrizedCycleTrace b (.hardSphere a) T).symm)
  let _ : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  have hQ (i : I) (s : Finset (HardSphereEigenIndex b a)) :
      (∑ j ∈ s, trialBoltzmannWeight T (M i j) (E j * M i j + F i j)) ≤ Q i := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ (U i))).mp
    apply le_vacantSiteEvent_measure_of_dyadic b t hr₀ (z i) μ
    intro n
    have h := radialVacancyTrialWeight_sum_le_dyadic_trace b a hL hr₁ (z i) T n s
    rw [permutationLoopMeasure_vacancyDyadicEvent_eq_trace]
    exact ENNReal.ofReal_le_ofReal h
  have hZreal : partitionFunction E T = interactionPartitionFunction b (.hardSphere a) T := rfl
  have hLower := sum_holeTrace_ge_of_cutoffTrials T E M F Q (hardSphereBoltzmannTrace b a T).1
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    hW (fun j ↦ hMass.trans (sum_radialVacancyEigenMass_ge b a z hSep j))
    (fun j ↦ hD b a hL z hSep j) hQ
  have hA : 0 ≤ A := mul_nonneg hW.le (Real.exp_nonneg _)
  have hSum : ENNReal.ofReal A * Z ≤ ∑ i, μ (U i) := by
    have h := ENNReal.ofReal_le_ofReal hLower
    change ENNReal.ofReal (A * partitionFunction E T) ≤ ENNReal.ofReal (∑ i, Q i) at h
    rw [ENNReal.ofReal_mul hA, hZreal, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at h
    simpa only [Z, Q, ENNReal.ofReal_toReal (measure_ne_top μ _)] using h
  have hZ₀ : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ).ne'
  let ν := canonicalLoopMeasure b (.hardSphere a) T
  have hν (i : I) : ν (U i) = Z⁻¹ * μ (U i) := by
    change (Z⁻¹ • μ) (U i) = _
    rw [Measure.smul_apply, smul_eq_mul]
  have hInt : (∫⁻ p, vacantSiteCount b t (2 * a.val) z p ∂ν) = ∑ i, ν (U i) := by
    change (∫⁻ p, ∑ i, (U i).indicator 1 p ∂ν) = _
    have hMeas (i : I) : Measurable ((U i).indicator (1 : CanonicalLoopSample b → ℝ≥0∞)) :=
      measurable_const.indicator (measurableSet_vacantSiteEvent b t (2 * a.val) (z i))
    rw [lintegral_finsetSum _ (fun i _ ↦ hMeas i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_indicator (measurableSet_vacantSiteEvent b t (2 * a.val) (z i))]
    change (∫⁻ _p, 1 ∂ν.restrict (U i)) = ν (U i)
    rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
  change ENNReal.ofReal A ≤ ∫⁻ p, vacantSiteCount b t (2 * a.val) z p ∂ν
  rw [hInt]
  calc
    _ = Z⁻¹ * (ENNReal.ofReal A * Z) := by
      rw [mul_comm (ENNReal.ofReal A) Z, ← mul_assoc, ENNReal.inv_mul_cancel hZ₀ ENNReal.ofReal_ne_top, one_mul]
    _ ≤ Z⁻¹ * ∑ i, μ (U i) := mul_le_mul_of_nonneg_left hSum zero_le
    _ = _ := by rw [Finset.mul_sum]; simp only [hν]

set_option maxHeartbeats 950000 in
/-- At dilute bounded density a separated grid has a mean vacancy
count bounded below by a positive constant times the volume. -/
theorem exists_extensive_hardSphere_vacancyMean (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ η > (0 : ℝ), ∀ (b : Box), 20 * a.val ≤ b.side.val → (b.particles : ℝ) ≤ D * b.volume →
      0 < interactionPartitionFunction b (.hardSphere a) T →
      ∃ m : ℕ, 0 < m ∧
        (∀ i j : Fin 3 → Fin m, i ≠ j → 10 * a.val ≤
          torusDistance b.side (torusMeshCenter b.side i) (torusMeshCenter b.side j)) ∧
        ENNReal.ofReal (η * b.volume) ≤ ∫⁻ p, vacantSiteCount b (T.val⁻¹ / 2) (2 * a.val) (torusMeshCenter b.side (m := m)) p
          ∂canonicalLoopMeasure b (.hardSphere a) T := by
  obtain ⟨C, hC, hMean⟩ := exists_hardSphere_vacancyMean_ge.{0}
  let c := (2 * (20 * a.val) ^ 3)⁻¹
  let η := c * Real.exp (-((C / a.val ^ 2 * D) / c) / T.val)
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) a.property) _))
  refine ⟨η, mul_pos hc (Real.exp_pos _), fun b hL hN hZ ↦ ?_⟩
  obtain ⟨m, hm, hSep, hLo, _⟩ := exists_vacancy_mesh b.side a.property hL
  let W := c * b.volume
  have hW : 0 < W := mul_pos hc b.volume_pos
  have hP : 0 < (20 * a.val) ^ 3 := pow_pos (mul_pos (by norm_num) a.property) 3
  have hdil : D ≤ c := by
    show D ≤ (2 * (20 * a.val) ^ 3)⁻¹
    rw [← one_div]
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP)).mpr
    nlinarith [mul_nonneg hD.le hP.le]
  have hMV : W ≤ (Fintype.card (Fin 3 → Fin m) : ℝ) - b.particles := by
    have hM : 2 * W ≤ (Fintype.card (Fin 3 → Fin m) : ℝ) := by
      convert hLo using 1
      change 2 * ((2 * (20 * a.val) ^ 3)⁻¹ * b.side.val ^ 3) = b.side.val ^ 3 / (20 * a.val) ^ 3
      field_simp [a.property.ne']
    have hN' : (b.particles : ℝ) ≤ W := hN.trans (mul_le_mul_of_nonneg_right hdil b.volume_pos.le)
    linarith
  have hL' : 6 * a.val < b.side.val := by linarith [a.property]
  have hLower := hMean b a hL' T (torusMeshCenter b.side) hSep hZ W hW hMV
  have hEnergy : (C / a.val ^ 2 * b.particles) / W ≤ (C / a.val ^ 2 * D) / c := by
    apply (div_le_iff₀ hW).mpr
    calc
      _ ≤ (C / a.val ^ 2 * D) * b.volume := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by dsimp only [W]; field_simp [hc.ne']
  refine ⟨m, hm, hSep, le_trans (ENNReal.ofReal_le_ofReal ?_) hLower⟩
  calc
    η * b.volume = W * Real.exp (-((C / a.val ^ 2 * D) / c) / T.val) := by unfold η W; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hEnergy) T.property.le)) hW.le

end
end BoseEinstein
