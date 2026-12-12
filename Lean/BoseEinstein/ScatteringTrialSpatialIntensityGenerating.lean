import BoseEinstein.ScatteringTrialSpatialGeneratingLimit
import BoseEinstein.ScatteringTrialSpatialListFinite

/-!
# The normalized Weyl generator is the spatial compound Poisson generator
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators
open private spatialOpenProduct spatialLoopProduct from BoseEinstein.ScatteringTrialSpatialListIntensity
open private scatteringSpatialThermalKernel_ne_top from BoseEinstein.ScatteringTrialKernelPointwise
open private scatteringSpatialLoopDensity_mass_eq_trace from BoseEinstein.ScatteringTrialSpatialListFinite
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition

noncomputable section

/-- The test applied to all physical points in a single list. -/
def scatteringSpatialListTest (L : SideLength) (g : Torus L → ℝ≥0∞)
    (X : ScatteringTrialOrderedList (Torus L)) : ℝ≥0∞ := ∏ i, g (X.2 i)

theorem measurable_scatteringSpatialListTest (L : SideLength) {g : Torus L → ℝ≥0∞} (hg : Measurable g) :
    Measurable (scatteringSpatialListTest L g) := by
  apply measurable_coherentPosition_of_sectors
  intro n
  change Measurable (fun X : Fin n → Torus L ↦ ∏ i, g (X i))
  exact Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))

theorem scatteringSpatialListTest_le_one (L : SideLength) {g : Torus L → ℝ≥0∞}
    (hg₁ : ∀ x, g x ≤ 1) (X : ScatteringTrialOrderedList (Torus L)) :
    scatteringSpatialListTest L g X ≤ 1 :=
  Finset.prod_le_one (fun i _ ↦ hg₁ (X.2 i))

private theorem loopDensity_ne_top (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (n : ℕ) (X : Fin (n + 1) → Torus L) :
    scatteringSpatialLoopDensity L β m n X ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by positivity)
  · exact ENNReal.prod_ne_top (fun i _ ↦ scatteringSpatialThermalKernel_ne_top L hβ m _ _)

private theorem openDensity_ne_top (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m D : ℝ) (n : ℕ) (X : Fin (n + 1) → Torus L) :
    scatteringSpatialOpenDensity L β m D n X ≠ ∞ := by
  unfold scatteringSpatialOpenDensity spatialOpenProduct openChainWeight
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne)
  · exact ENNReal.prod_ne_top (fun _ _ ↦ scatteringSpatialThermalKernel_ne_top L hβ m _ _)

private theorem lintegral_weighted_loop_toReal (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (n : ℕ) {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X : Fin (n + 1) → Torus L, (∏ i, g (X i)) * scatteringSpatialLoopDensity L β m n X ∂Measure.pi (fun _ ↦ volume)).toReal =
      scatteringSpatialWeightedLoop L β m g n / (n + 1) := by
  let F (X : Fin (n + 1) → Torus L) := (∏ i, g (X i)) * scatteringSpatialLoopDensity L β m n X
  have hF : Measurable F :=
    (Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))).mul
      (measurable_scatteringSpatialLoopDensity L β m n)
  have hFin (X : Fin (n + 1) → Torus L) : F X < ∞ :=
    ENNReal.mul_lt_top (ENNReal.prod_lt_top (fun i _ ↦ (hg₁ (X i)).trans_lt ENNReal.one_lt_top))
      (loopDensity_ne_top L hβ m n X).lt_top
  change (∫⁻ X, F X ∂Measure.pi (fun _ ↦ volume)).toReal = _
  rw [← integral_toReal hF.aemeasurable (Eventually.of_forall hFin)]
  unfold scatteringSpatialWeightedLoop
  have hN : (n + 1 : ℝ≥0∞).toReal = (n : ℝ) + 1 := by
    rw [← Nat.cast_add_one, ENNReal.toReal_natCast, Nat.cast_add_one]
  have he (X : Fin (n + 1) → Torus L) :
      ((F X).toReal : ℂ) =
        Complex.ofReal (((n : ℝ) + 1)⁻¹) * ((∏ i, ((g (X i)).toReal : ℂ)) *
          ∏ i, ((scatteringSpatialThermalKernel L β m (X i) (X (finRotate (n + 1) i))).toReal : ℂ)) := by
    simp only [F, scatteringSpatialLoopDensity, spatialLoopProduct, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_inv, hN, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_inv, mul_left_comm]
  have hI := integral_congr_ae (μ := (volume : Measure (Fin (n + 1) → Torus L))) (Eventually.of_forall he)
  rw [integral_const_mul, integral_complex_ofReal] at hI
  have hRe := congrArg Complex.re hI
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hRe
  exact hRe.trans (by rw [div_eq_mul_inv, mul_comm])

private theorem lintegral_weighted_open_toReal (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) (n : ℕ)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X : Fin (n + 1) → Torus L, (∏ i, g (X i)) * scatteringSpatialOpenDensity L β m D n X ∂Measure.pi (fun _ ↦ volume)).toReal =
      D * (1 - Real.exp (-(β * m))) ^ 2 * scatteringSpatialWeightedOpen L β m g n := by
  let F (X : Fin (n + 1) → Torus L) := (∏ i, g (X i)) * scatteringSpatialOpenDensity L β m D n X
  let c := D * (1 - Real.exp (-(β * m))) ^ 2
  have hF : Measurable F :=
    (Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))).mul
      (measurable_scatteringSpatialOpenDensity L β m D n)
  have hFin (X : Fin (n + 1) → Torus L) : F X < ∞ :=
    ENNReal.mul_lt_top (ENNReal.prod_lt_top (fun i _ ↦ (hg₁ (X i)).trans_lt ENNReal.one_lt_top))
      (openDensity_ne_top L hβ m D n X).lt_top
  have hz : Real.exp (-(β * m)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  have hR : (1 - scatteringThermalStepMass β m).toReal = 1 - Real.exp (-(β * m)) := by
    rw [scatteringThermalStepMass, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hz.le) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change (∫⁻ X, F X ∂Measure.pi (fun _ ↦ volume)).toReal = _
  rw [← integral_toReal hF.aemeasurable (Eventually.of_forall hFin)]
  unfold scatteringSpatialWeightedOpen
  have he (X : Fin (n + 1) → Torus L) :
      ((F X).toReal : ℂ) = (c : ℂ) * ((∏ i, ((g (X i)).toReal : ℂ)) *
          ∏ i : Fin n, ((scatteringSpatialThermalKernel L β m (X i.castSucc) (X i.succ)).toReal : ℂ)) := by
    have hX : Fin.cons (α := fun _ ↦ Torus L) (X 0) (fun i : Fin n ↦ X i.succ) = X := Fin.cons_self_tail X
    simp only [F, scatteringSpatialOpenDensity, spatialOpenProduct, openChainWeight, hX,
      ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow, ENNReal.toReal_ofReal hD, hR,
      Complex.ofReal_mul, Complex.ofReal_prod, c, mul_left_comm]
  have hI := integral_congr_ae (μ := (volume : Measure (Fin (n + 1) → Torus L))) (Eventually.of_forall he)
  rw [integral_const_mul, integral_complex_ofReal] at hI
  have hRe := congrArg Complex.re hI
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hRe
  exact hRe


private theorem lintegral_unweightedLoop_toReal (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (n : ℕ) :
    (∫⁻ X : Fin (n + 1) → Torus L, scatteringSpatialLoopDensity L β m n X ∂Measure.pi (fun _ ↦ volume)).toReal =
      (∑' k, massiveIdealModeWeight L β m k ^ (n + 1)) / (n + 1) := by
  have hNon : 0 ≤ ∑' k, massiveIdealModeWeight L β m k ^ (n + 1) :=
    tsum_nonneg (fun k ↦ pow_nonneg (Real.exp_nonneg _) _)
  rw [scatteringSpatialLoopDensity_mass_eq_trace L hβ m n, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hNon]
  rw [div_eq_mul_inv, mul_comm]

private theorem lintegral_unweightedOpen_toReal (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) (n : ℕ) :
    (∫⁻ X : Fin (n + 1) → Torus L, scatteringSpatialOpenDensity L β m D n X ∂Measure.pi (fun _ ↦ volume)).toReal =
      D * (1 - Real.exp (-(β * m))) ^ 2 * (Real.exp (-(β * m)) ^ n * L.val ^ 3) := by
  have hz : Real.exp (-(β * m)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  rw [lintegral_scatteringSpatialOpenDensity L hβ m D n, torus_volume_univ, scatteringThermalStepMass]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hz.le) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofReal (pow_nonneg L.property.le _), mul_assoc]

set_option maxHeartbeats 900000 in
private theorem scatteringSpatialLogSeries_eq_intensityDifference (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∑' n, scatteringSpatialLogTerm L β m D g n) =
      (∫⁻ X, scatteringSpatialListTest L g X ∂scatteringSpatialListIntensity L β m D).toReal -
        (scatteringSpatialListIntensity L β m D).real univ := by
  let ν := scatteringSpatialListIntensity L β m D
  let : IsFiniteMeasure ν := isFiniteMeasure_scatteringSpatialListIntensity L hβ hm D
  let F := scatteringSpatialListTest L g
  let b (n : ℕ) (X : Fin (n + 1) → Torus L) :=
    scatteringSpatialLoopDensity L β m n X + scatteringSpatialOpenDensity L β m D n X
  let w (n : ℕ) (X : Fin (n + 1) → Torus L) := ∏ i, g (X i)
  let c (n : ℕ) := ∫⁻ X, w n X * b n X ∂Measure.pi (fun _ ↦ volume)
  let e (n : ℕ) := ∫⁻ X, b n X ∂Measure.pi (fun _ ↦ volume)
  have hb (n : ℕ) : Measurable (b n) :=
    (measurable_scatteringSpatialLoopDensity L β m n).add (measurable_scatteringSpatialOpenDensity L β m D n)
  have hw (n : ℕ) : Measurable (w n) :=
    Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))
  have hDsum : ν univ = ∑' n, e n := by
    unfold ν scatteringSpatialListIntensity
    rw [Measure.sum_apply _ MeasurableSet.univ]
    apply tsum_congr
    intro n
    rw [Measure.map_apply (measurable_coherentPosition_mk _) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hCsum : (∫⁻ X, F X ∂ν) = ∑' n, c n := by
    unfold ν scatteringSpatialListIntensity
    rw [lintegral_sum_measure]
    apply tsum_congr
    intro n
    rw [lintegral_map (measurable_scatteringSpatialListTest L hg) (measurable_coherentPosition_mk _)]
    change (∫⁻ X, w n X ∂(Measure.pi (fun _ ↦ (volume : Measure (Torus L)))).withDensity (b n)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (hb n) (hw n)]
    exact lintegral_congr (fun _ ↦ mul_comm _ _)
  have hEfin : (∑' n, e n) ≠ ∞ := hDsum.symm.trans_ne (measure_ne_top ν _)
  have hCfin : (∑' n, c n) ≠ ∞ := hCsum.symm.trans_ne
    (ne_top_of_le_ne_top (measure_ne_top ν univ) (by
      simpa only [lintegral_const, one_mul] using lintegral_mono (μ := ν) (scatteringSpatialListTest_le_one L hg₁)))
  have hC (n : ℕ) : c n ≠ ∞ := ne_top_of_le_ne_top hCfin (ENNReal.le_tsum n)
  have hE (n : ℕ) : e n ≠ ∞ := ne_top_of_le_ne_top hEfin (ENNReal.le_tsum n)
  rw [hCsum, measureReal_def, hDsum, ENNReal.tsum_toReal_eq hC, ENNReal.tsum_toReal_eq hE,
    ← Summable.tsum_sub (ENNReal.summable_toReal hCfin) (ENNReal.summable_toReal hEfin)]
  apply tsum_congr
  intro n
  have hc1 : c n = (∫⁻ X, w n X * scatteringSpatialLoopDensity L β m n X ∂Measure.pi (fun _ ↦ volume)) +
      ∫⁻ X, w n X * scatteringSpatialOpenDensity L β m D n X ∂Measure.pi (fun _ ↦ volume) := by
    simp_rw [c, b, mul_add]
    exact lintegral_add_left ((hw n).mul (measurable_scatteringSpatialLoopDensity L β m n)) _
  have hc2 : e n = (∫⁻ X, scatteringSpatialLoopDensity L β m n X ∂Measure.pi (fun _ ↦ volume)) +
      ∫⁻ X, scatteringSpatialOpenDensity L β m D n X ∂Measure.pi (fun _ ↦ volume) :=
    lintegral_add_left (measurable_scatteringSpatialLoopDensity L β m n) _
  have hSub {a b : ℝ≥0∞} (h : a + b ≠ ∞) : a ≠ ∞ ∧ b ≠ ∞ :=
    ENNReal.add_ne_top.mp h
  obtain ⟨hcL, hcO⟩ := hSub (hc1 ▸ hC n)
  obtain ⟨heL, heO⟩ := hSub (hc2 ▸ hE n)
  rw [hc1, hc2, ENNReal.toReal_add hcL hcO, ENNReal.toReal_add heL heO]
  unfold w
  rw [lintegral_weighted_loop_toReal L hβ m n hg hg₁,
    lintegral_weighted_open_toReal L hβ hm hD n hg hg₁, lintegral_unweightedLoop_toReal L hβ m n,
    lintegral_unweightedOpen_toReal L hβ hm hD n, scatteringSpatialLogTerm, sub_div, mul_sub]
  ring

/-- Exact equality of the Weyl position multiplicative generator and
that of the Poisson family of physical ordered lists. -/
theorem lintegral_weylDisplacedThermalPosition_eq_spatialPoissonGenerating (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalPosition L hβ hm D) =
      ∫⁻ Y, ∏ i, scatteringSpatialListTest L g (Y.2 i)
        ∂coherentPoissonPosition (scatteringSpatialListIntensity L β m D) := by
  let ν := scatteringSpatialListIntensity L β m D
  let : IsFiniteMeasure ν := isFiniteMeasure_scatteringSpatialListIntensity L hβ hm D
  rw [lintegral_weylDisplacedThermalPosition_eq_exp_spatialSeries L hβ hm hD hg hg₁,
    scatteringSpatialLogSeries_eq_intensityDifference L hβ hm hD hg hg₁]
  apply (coherentPoissonPosition_generating ν (measurable_scatteringSpatialListTest L hg) ?_).symm
  exact ne_top_of_le_ne_top (measure_ne_top ν univ) (by
    simpa only [lintegral_const, one_mul] using lintegral_mono (μ := ν) (scatteringSpatialListTest_le_one L hg₁))

end
end BoseEinstein

