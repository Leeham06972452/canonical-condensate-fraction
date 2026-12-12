import BoseEinstein.CuttingSpectralMixture
import BoseEinstein.CuttingTranslations

/-!
# Choosing the seam with small mean particle loss
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

private def cuttingDiscardProbability (L : SideLength) (w : ℝ) (x : Torus L) : ℝ :=
  Real.cos (cuttingSeamAngle L w x) ^ 2

private theorem continuous_cuttingDiscardProbability (L : SideLength) {w : ℝ} (hw : 0 < w) :
    Continuous (cuttingDiscardProbability L w) :=
  (Real.continuous_cos.comp (continuous_cuttingSeamAngle L hw)).pow 2

private theorem cuttingDiscardProbability_le_one (L : SideLength) (w : ℝ) (x : Torus L) :
    cuttingDiscardProbability L w x ≤ 1 := by
  unfold cuttingDiscardProbability
  linarith [Real.sin_sq_add_cos_sq (cuttingSeamAngle L w x), sq_nonneg (Real.sin (cuttingSeamAngle L w x))]

private def cuttingDiscardIntegrand (b : Box) (w : ℝ) (ψ : ConfigurationL2 b) (z : Torus b.side)
    (X : Configuration b) : ℝ :=
  (∑ i, cuttingDiscardProbability b.side w (X i + z)) * ‖ψ X‖ ^ 2

private def cuttingDiscardMean (b : Box) (w : ℝ) (ψ : ConfigurationL2 b) (z : Torus b.side) : ℝ :=
  ∫ X, cuttingDiscardIntegrand b w ψ z X

private theorem cuttingDiscardIntegrand_nonneg (b : Box) (w : ℝ) (ψ : ConfigurationL2 b)
    (z : Torus b.side) (X : Configuration b) : 0 ≤ cuttingDiscardIntegrand b w ψ z X :=
  mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

private theorem cuttingDiscardIntegrand_le (b : Box) (w : ℝ) (ψ : ConfigurationL2 b)
    (z : Torus b.side) (X : Configuration b) :
    cuttingDiscardIntegrand b w ψ z X ≤ (b.particles : ℝ) * ‖ψ X‖ ^ 2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    (∑ i, cuttingDiscardProbability b.side w (X i + z)) ≤ ∑ _ : Fin b.particles, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ ↦ cuttingDiscardProbability_le_one b.side w (X i + z))
    _ = _ := by simp

private theorem integrable_cuttingDiscardIntegrand (b : Box) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) (z : Torus b.side) : Integrable (cuttingDiscardIntegrand b w ψ z) := by
  have hψ := (Lp.memLp ψ).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hQ (i : Fin b.particles) :
      Measurable (fun X : Configuration b ↦ cuttingDiscardProbability b.side w (X i + z)) :=
    (continuous_cuttingDiscardProbability b.side hw).measurable.comp
      ((measurable_pi_apply i : Measurable (fun X : Configuration b ↦ X i)).add measurable_const)
  have hS : Measurable (fun X : Configuration b ↦ ∑ i, cuttingDiscardProbability b.side w (X i + z)) :=
    Finset.measurable_sum _ (fun i _ ↦ hQ i)
  refine (hψ.const_mul (b.particles : ℝ)).mono'
    (hS.aestronglyMeasurable.mul hψ.aestronglyMeasurable) (Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_of_nonneg (cuttingDiscardIntegrand_nonneg b w ψ z X)]
  exact cuttingDiscardIntegrand_le b w ψ z X

private theorem norm_cuttingAssignedOperator_sq_integral (b : Box) {w : ℝ} (hw : 0 < w)
    (s : Fin b.particles → Bool) (ψ : ConfigurationL2 b) :
    ‖cuttingAssignedOperator b hw s ψ‖ ^ 2 =
      ∫ X, ‖cuttingAssignedWave b (cuttingSeamAngle b.side w) s ψ X‖ ^ 2 := by
  let C := cuttingAssignedOperator b hw s ψ
  let F := cuttingAssignedWave b (cuttingSeamAngle b.side w) s ψ
  have hEq : C =ᵐ[volume] F := cuttingAssignedOperator_ae b hw s ψ
  have hF : MemLp F 2 volume := MemLp.ae_eq hEq (Lp.memLp C)
  have h : hF.toLp F = C := Lp.ext (hF.coeFn_toLp.trans hEq.symm)
  change ‖C‖ ^ 2 = ∫ X, ‖F X‖ ^ 2
  rw [← h]
  exact norm_toLp_complex_sq hF

private theorem cuttingBornDiscardedCount_hasSum_integral (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    {u : Jet b} (hu : u ∈ formDomain b v) :
    HasSum (fun a ↦ (cuttingDiscardedCount a.1 : ℝ) * cuttingBornWeight b v hw u.1 a)
      (cuttingDiscardMean b w u.1 0) := by
  have h := cuttingBornDiscardedCount_hasSum b v hw hu
  have hI (s : Fin b.particles → Bool) : Integrable (fun X ↦
      (cuttingDiscardedCount s : ℝ) * ‖cuttingAssignedWave b (cuttingSeamAngle b.side w) s u.1 X‖ ^ 2) := by
    have hF := MemLp.ae_eq (cuttingAssignedOperator_ae b hw s u.1) (Lp.memLp _)
    exact (hF.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _
  simp_rw [norm_cuttingAssignedOperator_sq_integral, ← integral_const_mul] at h
  rw [← integral_finsetSum _ (fun s _ ↦ hI s)] at h
  simp_rw [sum_cuttingAssignedWave_discardedCount] at h
  simpa only [cuttingDiscardMean, cuttingDiscardIntegrand, cuttingDiscardProbability, add_zero] using h

private theorem cuttingDiscardMean_translate (b : Box) (w : ℝ) (ψ : ConfigurationL2 b) (z : Torus b.side) :
    cuttingDiscardMean b w (cuttingTranslationL2 b (-z) ψ) 0 = cuttingDiscardMean b w ψ z := by
  unfold cuttingDiscardMean
  let a : Configuration b := fun _ ↦ -z
  let _ := configurationVolume_isAddHaarMeasure b
  calc
    _ = ∫ X : Configuration b, cuttingDiscardIntegrand b w ψ z (X + a) := by
      apply integral_congr_ae
      filter_upwards [cuttingTranslationL2_ae b (-z) ψ] with X hX
      change cuttingTranslationL2 b (-z) ψ X = ψ (X + a) at hX
      simp only [cuttingDiscardIntegrand, add_zero, hX, a, Pi.add_apply, add_assoc, neg_add_cancel]
    _ = _ := integral_add_right_eq_self (cuttingDiscardIntegrand b w ψ z) a

private def cuttingPositionMeasure (b : Box) (ψ : ConfigurationL2 b) : Measure (Configuration b) :=
  volume.withDensity (fun X ↦ ENNReal.ofReal (‖ψ X‖ ^ 2))

private theorem cuttingPositionMeasure_mass (b : Box) (ψ : ConfigurationL2 b) :
    cuttingPositionMeasure b ψ univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have hψ := norm_toLp_complex_sq (Lp.memLp ψ)
  rw [Lp.toLp_coeFn] at hψ
  rw [cuttingPositionMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hψ]
  exact (ofReal_integral_eq_lintegral_ofReal ((Lp.memLp ψ).integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

private def cuttingMixturePositionMeasure {I : Type*} (b : Box) (u : I → Jet b) (p : I → ℝ) :
    Measure (Configuration b) :=
  Measure.sum (fun i ↦ ENNReal.ofReal (p i) • cuttingPositionMeasure b (u i).1)

private theorem cuttingMixturePositionMeasure_probability {I : Type*} (b : Box) (u : I → Jet b)
    (hN : ∀ i, ‖(u i).1‖ = 1) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) :
    IsProbabilityMeasure (cuttingMixturePositionMeasure b u p) := by
  constructor
  rw [cuttingMixturePositionMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, cuttingPositionMeasure_mass, hN, one_pow, ENNReal.ofReal_one, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hP.summable, hP.tsum_eq, ENNReal.ofReal_one]

private theorem cuttingDiscardMean_eq_numberLoss (b : Box) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) (z : Torus b.side) :
    ENNReal.ofReal (cuttingDiscardMean b w ψ z) =
      cuttingNumberLoss b (cuttingPositionMeasure b ψ) (fun x ↦ ENNReal.ofReal (cuttingDiscardProbability b.side w x)) z := by
  have hρ : Measurable (fun X : Configuration b ↦ ENNReal.ofReal (‖ψ X‖ ^ 2)) :=
    ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2).ennreal_ofReal
  have hQ (i : Fin b.particles) : Measurable (fun X : Configuration b ↦
      ENNReal.ofReal (cuttingDiscardProbability b.side w (X i + z))) :=
    (((continuous_cuttingDiscardProbability b.side hw).measurable.comp
      ((measurable_pi_apply i : Measurable (fun X : Configuration b ↦ X i)).add measurable_const))).ennreal_ofReal
  rw [cuttingDiscardMean, ofReal_integral_eq_lintegral_ofReal (integrable_cuttingDiscardIntegrand b hw ψ z)
    (Eventually.of_forall (cuttingDiscardIntegrand_nonneg b w ψ z)), cuttingNumberLoss, cuttingPositionMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hρ (Finset.measurable_sum _ (fun i _ ↦ hQ i))]
  apply lintegral_congr
  intro X
  have hn (i : Fin b.particles) : 0 ≤ cuttingDiscardProbability b.side w (X i + z) := sq_nonneg _
  change ENNReal.ofReal ((∑ i, cuttingDiscardProbability b.side w (X i + z)) * ‖ψ X‖ ^ 2) =
    ENNReal.ofReal (‖ψ X‖ ^ 2) * ∑ i, ENNReal.ofReal (cuttingDiscardProbability b.side w (X i + z))
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg (fun i _ ↦ hn i)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn i), mul_comm]

set_option maxHeartbeats 650000 in
/-- A common translation puts the cut in a position losing at most the
collar volume fraction of the particles in a spectral mixture. -/
theorem exists_cuttingSpectralTranslation_discardedCount_le {I : Type*} (b : Box) (v : Interaction)
    {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε)
    (u : I → Jet b) (hU : ∀ i, u i ∈ formDomain b v) (hN : ∀ i, ‖(u i).1‖ = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) :
    ∃ z : Torus b.side,
      let q := cuttingSpectralWeights b v hw (fun i ↦ cuttingTranslationJet b (-z) (u i)) p
      Summable (fun a ↦ q a * (cuttingDiscardedCount a.1 : ℝ)) ∧
        (∑' a, q a * (cuttingDiscardedCount a.1 : ℝ)) ≤ (b.particles : ℝ) * (6 * w / b.side.val) + ε := by
  let μ := cuttingMixturePositionMeasure b u p
  have hProb : IsProbabilityMeasure μ := cuttingMixturePositionMeasure_probability b u hN p hp hP
  let g (x : Torus b.side) := ENNReal.ofReal (cuttingDiscardProbability b.side w x)
  have hg : Measurable g := (continuous_cuttingDiscardProbability b.side hw).measurable.ennreal_ofReal
  have hBound (x : Torus b.side) : g x ≤ (cuttingSeamCollar b.side w).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ cuttingSeamCollar b.side w
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (cuttingDiscardProbability_le_one b.side w x)
    · rw [indicator_of_notMem hx]
      simp only [g, cuttingDiscardProbability, cuttingSeamAngle_cos_eq_zero_off_collar b.side hw x hx,
        zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, le_refl]
  obtain ⟨z, hz⟩ := @exists_cutting_seam_numberLoss_le b μ hProb g hg w ε hw.le hε hBound
  let t (i : I) := cuttingTranslationJet b (-z) (u i)
  let M (i : I) := cuttingDiscardMean b w (u i).1 z
  have hU' (i : I) : t i ∈ formDomain b v := cuttingTranslationJet_mem_formDomain b v (-z) (hU i)
  have hN' (i : I) : ‖(t i).1‖ = 1 := ((cuttingTranslationL2 b (-z)).norm_map (u i).1).trans (hN i)
  have hM (i : I) : HasSum (fun a ↦ (cuttingDiscardedCount a.1 : ℝ) * cuttingBornWeight b v hw (t i).1 a) (M i) := by
    have h := cuttingBornDiscardedCount_hasSum_integral b v hw (hU' i)
    rw [show (t i).1 = cuttingTranslationL2 b (-z) (u i).1 from cuttingTranslationJet_fst b (-z) _,
      cuttingDiscardMean_translate] at h
    exact h
  have hM₀ (i : I) : 0 ≤ M i := integral_nonneg (cuttingDiscardIntegrand_nonneg b w (u i).1 z)
  have hM₁ (i : I) : M i ≤ b.particles := by
    have hSq := norm_toLp_complex_sq (Lp.memLp (u i).1)
    rw [Lp.toLp_coeFn, hN i, one_pow] at hSq
    calc
      _ ≤ ∫ X : Configuration b, (b.particles : ℝ) * ‖(u i).1 X‖ ^ 2 :=
        integral_mono (integrable_cuttingDiscardIntegrand b hw (u i).1 z)
          (((Lp.memLp (u i).1).integrable_norm_pow (by norm_num)).const_mul _) (cuttingDiscardIntegrand_le b w (u i).1 z)
      _ = _ := by rw [integral_const_mul, ← hSq, mul_one]
  have hS : Summable (fun i ↦ p i * M i) := (hP.summable.mul_right (b.particles : ℝ)).of_nonneg_of_le
    (fun i ↦ mul_nonneg (hp i) (hM₀ i)) (fun i ↦ mul_le_mul_of_nonneg_left (hM₁ i) (hp i))
  have hSum : ENNReal.ofReal (∑' i, p i * M i) = cuttingNumberLoss b μ g z := by
    rw [cuttingNumberLoss, show μ = Measure.sum _ from rfl, lintegral_sum_measure]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hp i) (hM₀ i)) hS]
    apply tsum_congr
    intro i
    rw [ENNReal.ofReal_mul (hp i), lintegral_smul_measure, smul_eq_mul, cuttingDiscardMean_eq_numberLoss b hw]
    rfl
  have hLimit : (∑' i, p i * M i) ≤ (b.particles : ℝ) * (6 * w / b.side.val) + ε := by
    rw [← hSum] at hz
    have hK : 0 ≤ (b.particles : ℝ) * (6 * w / b.side.val) + ε := add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hw.le) b.side.property.le)) hε.le
    exact (ENNReal.ofReal_le_ofReal_iff hK).1 hz
  obtain ⟨hSumQ, hQ⟩ := cuttingSpectral_discardedCount_le b v hw t hU' hN' p hp hP M hM hS
  exact ⟨z, hSumQ, hQ.trans hLimit⟩

end
end BoseEinstein
