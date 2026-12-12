import BoseEinstein.SparseProbeAnchorCellBridgeMajorant

/-! The root-read bin starting at the fixed pin has a deterministic
reference start. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbeBridgeSingleBinSlope from BoseEinstein.SparseProbeBridgeSingleBinRegression
open private sparseProbe_gaussianPDFReal_broaden_leave_decay from BoseEinstein.SparseProbeBridgeBinGaussianMajorant
open private sparseProbeBridgeCoordinates sparseProbeBridgeCoordinates_preserving
  from BoseEinstein.SparseProbePhysicalSameArmContact
open private sparseProbe_measure_pi_mono measurable_sparseProbePhysicalScalarBinRecord sparseProbePhysicalBinRecord_readMap
  from BoseEinstein.SparseProbePhysicalBridgeBinVectorMajorant
open private pi_smul_finite from BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion

noncomputable section

private theorem sparseProbe_gaussianReal_shift_le_four {d : ℝ≥0} (hd : 0 < d) (a : ℝ) :
    gaussianReal a d ≤ ENNReal.ofReal (2 * Real.exp (a ^ 2 / (2 * d))) • gaussianReal 0 (4 * d) := by
  rw [gaussianReal_of_var_ne_zero _ hd.ne', gaussianReal_of_var_ne_zero _ (by positivity : 0 < 4 * d).ne',
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine ae_of_all _ fun x ↦ ?_
  have h := sparseProbe_gaussianPDFReal_shift_broaden hd x a 0
  rw [sub_zero, sparseProbe_gaussianPDFReal_broaden_leave_decay (by positivity : 0 < 2 * d),
    show 2 * (2 * d) = 4 * d by ring] at h
  have h₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hExp : Real.exp (-x ^ 2 / (4 * (2 * d : ℝ≥0))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hBound : gaussianPDFReal a d x ≤
      (2 * Real.exp (a ^ 2 / (2 * d))) * gaussianPDFReal 0 (4 * d) x := by
    refine h.trans ?_
    calc
      _ ≤ (Real.sqrt 2 * Real.exp (a ^ 2 / (2 * d))) *
          ((Real.sqrt 2 * 1) * gaussianPDFReal 0 (4 * d) x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExp (Real.sqrt_nonneg _)) (gaussianPDFReal_nonneg _ _ _)) (by positivity)
      _ = (Real.sqrt 2) ^ 2 * Real.exp (a ^ 2 / (2 * d)) * gaussianPDFReal 0 (4 * d) x := by ring
      _ = _ := by rw [h₂]
  change gaussianPDF a d x ≤ ENNReal.ofReal (2 * Real.exp (a ^ 2 / (2 * d))) * gaussianPDF 0 (4 * d) x
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hBound

private theorem sparseProbeRegressionGaussianMeasure_zero (m a : ℝ) (d : ℝ≥0) :
    sparseProbeRegressionGaussianMeasure m 0 a 0 d = (gaussianReal m 0).prod (gaussianReal a d) := by
  unfold sparseProbeRegressionGaussianMeasure
  simp only [zero_mul, sub_zero]
  change ((gaussianReal 0 0).prod (gaussianReal a d)).map (Prod.map (fun x ↦ m + x) id) = _
  have hm : Measurable (fun x : ℝ ↦ m + x) := by fun_prop
  rw [← Measure.map_prod_map _ _ hm measurable_id, gaussianReal_map_const_add, zero_add, Measure.map_id]

private theorem sparseProbePhysicalScalarInitialBinRecord_le (t : Time) (h0t : (0 : Time) ≤ t)
    (ht : (t : ℝ) < 1) (u v σ : ℝ) :
    let d := (t : ℝ)
    let a := d * (v - u)
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    0 < D →
    law.map (sparseProbePhysicalScalarBinRecord 0 t h0t u v σ) ≤
      ENNReal.ofReal (2 * Real.exp (a ^ 2 / (2 * D))) •
        ((gaussianReal u 0).prod (gaussianReal 0 (4 * D))).prod
          (bridgeLaw.map (fun β ↦ (σ * Real.sqrt d) • β)) := by
  intro d a D hD
  rw [sparseProbePhysicalScalarBinRecord_law 0 t h0t (by norm_num) (by simpa using ht)]
  have h0 : ((0 : Time) : ℝ) = 0 := rfl
  simp only [sparseProbeBridgeSingleBinSlope, h0, sub_zero, zero_mul, one_mul, add_zero,
    zero_div, Real.toNNReal_zero, mul_zero]
  rw [sparseProbeRegressionGaussianMeasure_zero, ← Measure.prod_smul_left, ← Measure.prod_smul_right]
  exact Measure.prod_mono (Measure.prod_mono le_rfl (sparseProbe_gaussianReal_shift_le_four hD a)) le_rfl

set_option maxHeartbeats 1200000 in
/-- The initial root-read bin has a deterministic reference start at
the proposed root and a full path law independent of the remote pin. -/
theorem sparseProbePhysicalDirectInitialBin_le_reference
    (L : SideLength) {τ : ℝ} (hτ : 0 < τ) (u v : Point)
    (t : Time) (h0t : (0 : Time) ≤ t) (ht₀ : (0 : ℝ) < (t : ℝ)) (ht : (t : ℝ) ≤ 1 / 2)
    {H : ℝ} (_hH : 0 ≤ H) (hPins : ∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * τ)) :
    let σ := Real.sqrt (2 * τ)
    let d := (t : ℝ)
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    Bridge.law.map (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime 0 t h0t)) ≤
      ENNReal.ofReal ((2 * Real.exp (H ^ 2)) ^ 3) •
        (sparseProbeReferenceBinRecord u 0 D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord L) := by
  intro σ d D
  let μ := Measure.pi (fun _ : Fin 3 ↦ Wiener.law)
  let R (j : Fin 3) := sparseProbePhysicalScalarBinRecord 0 t h0t (u j) (v j) σ
  let ρ (j : Fin 3) := ((gaussianReal (u j) 0).prod (gaussianReal 0 (4 * D))).prod
    (bridgeLaw.map (fun β ↦ (σ * Real.sqrt d) • β))
  let z := ENNReal.ofReal (2 * Real.exp (H ^ 2))
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hGap : 0 < 1 - d := by dsimp only [d]; linarith only [ht]
  have hD : (D : ℝ) = σ ^ 2 * (d * (1 - d)) := by
    unfold D
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ht₀.le hGap.le)]
    rfl
  have hD₀ : 0 < (D : ℝ) := by rw [hD]; exact mul_pos (sq_pos_of_pos hσ) (mul_pos ht₀ hGap)
  have hLow : σ ^ 2 * d / 2 ≤ (D : ℝ) := by
    rw [hD, mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - d by dsimp only [d]; linarith only [ht]) ht₀.le
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (sq_nonneg σ)
  have hR (j : Fin 3) : Measurable (R j) := measurable_sparseProbePhysicalScalarBinRecord 0 t h0t _ _ _
  have hρ (j : Fin 3) : IsProbabilityMeasure (ρ j) := by
    have : IsProbabilityMeasure (bridgeLaw.map (fun β : C(Time, ℝ) ↦ (σ * Real.sqrt d) • β)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun β : C(Time, ℝ) ↦
        (σ * Real.sqrt d) • β) bridgeLaw)).2 inferInstance
    unfold ρ
    infer_instance
  have hEach (j : Fin 3) : Wiener.law.map (R j) ≤ z • ρ j := by
    refine (sparseProbePhysicalScalarInitialBinRecord_le t h0t (by linarith only [ht])
      (u j) (v j) σ (NNReal.coe_pos.mp hD₀)).trans ?_
    rw [Measure.le_iff]
    intro S _
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    change (d * (v j - u j)) ^ 2 / (2 * (D : ℝ)) ≤ H ^ 2
    apply (div_le_iff₀ (by positivity : 0 < 2 * (D : ℝ))).mpr
    have hP : (v j - u j) ^ 2 ≤ H ^ 2 * σ ^ 2 := by
      rw [← mul_pow, ← sq_abs (v j - u j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hPins j) _
    have h₁ := mul_le_mul_of_nonneg_left hP (sq_nonneg d)
    have h₂ : d ^ 2 ≤ d := by
      have hh : d ≤ 1 := t.property.2
      nlinarith only [mul_le_mul_of_nonneg_left hh ht₀.le]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H ^ 2 * σ ^ 2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hLow (sq_nonneg H)
    rw [mul_pow]
    nlinarith only [h₁, h₃, h₄]
  have hRMeas : Measurable (fun ω : Fin 3 → Noise ↦ fun j ↦ R j (ω j)) :=
    Measurable.of_eval fun j ↦ (hR j).comp (measurable_pi_apply j)
  have hDom : μ.map (fun ω j ↦ R j (ω j)) ≤ z ^ 3 • Measure.pi ρ := by
    rw [Measure.pi_map_pi (fun j ↦ (hR j).aemeasurable)]
    refine (sparseProbe_measure_pi_mono _ _ hEach).trans_eq ?_
    rw [← pi_smul_finite ρ (fun _ ↦ z) (fun _ ↦ ENNReal.ofReal_ne_top), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hEq (ω : Fin 3 → Noise) := sparseProbePhysicalBinRecord_readMap L τ u v 0 t h0t ω
  have hPath : Measurable (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime 0 t h0t)) := by
    have hP : Measurable (fun β : Bridge.Noise ↦ openArmPinnedSamplePath L τ (u, v, β)) :=
      (measurable_openArmPinnedSamplePath L τ).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    let Q (p : ConfigurationPath 1 L) := p.comp (sparseProbeBridgeBinTime 0 t h0t)
    have hQ : Continuous Q := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp (continuous_fst.prodMk ((sparseProbeBridgeBinTime 0 t h0t).continuous.comp continuous_snd))
    exact hQ.measurable.comp hP
  rw [← sparseProbeBridgeCoordinates_preserving.map_eq, Measure.map_map hPath sparseProbeBridgeCoordinates_preserving.measurable]
  rw [show ((fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime 0 t h0t)) ∘
      sparseProbeBridgeCoordinates) = sparseProbeReadBinRecord L ∘ (fun ω j ↦ R j (ω j)) from funext hEq,
      ← Measure.map_map (measurable_sparseProbeReadBinRecord L) hRMeas, ENNReal.ofReal_pow (by positivity)]
  simp only [sparseProbeReferenceBinRecord, mul_zero]
  change _ ≤ z ^ 3 • (Measure.pi ρ).map (sparseProbeReadBinRecord L)
  rw [← Measure.map_smul _ (measurable_sparseProbeReadBinRecord L).aemeasurable]
  exact Measure.map_mono hDom (measurable_sparseProbeReadBinRecord L)

end
end BoseEinstein
