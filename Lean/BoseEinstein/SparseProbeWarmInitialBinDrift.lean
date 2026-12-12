import BoseEinstein.SparseProbeWarmBinDrift

/-! A root-starting bin pays only for its own drift. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbeBridgeCoordinates sparseProbeBridgeCoordinates_preserving
  from BoseEinstein.SparseProbePhysicalSameArmContact
open private sparseProbe_measure_pi_mono measurable_sparseProbePhysicalScalarBinRecord sparseProbePhysicalBinRecord_readMap
  from BoseEinstein.SparseProbePhysicalBridgeBinVectorMajorant
open private pi_smul_finite from BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion
open private sparseProbePhysicalScalarInitialBinRecord_le from BoseEinstein.SparseProbeRootInitialBinMajorant

noncomputable section

/-- The reference at the new root includes the zero-time bin with an
exponent based on the microscopic drift. -/
theorem sparseProbePhysicalDirectInitialBin_le_reference_of_binDrift
    (L : SideLength) {τ : ℝ} (hτ : 0 < τ) (u v : Point)
    (t : Time) (h0t : (0 : Time) ≤ t) (ht₀ : (0 : ℝ) < (t : ℝ)) (ht : (t : ℝ) ≤ 1 / 2)
    {W : ℝ} (hW : 0 ≤ W) (hDrift : ∀ j : Fin 3, (t : ℝ) * (v j - u j) ^ 2 ≤ (2 * τ) * W) :
    let σ := Real.sqrt (2 * τ)
    let d := (t : ℝ)
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    Bridge.law.map (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime 0 t h0t)) ≤
      ENNReal.ofReal ((2 * Real.exp (W)) ^ 3) •
        (sparseProbeReferenceBinRecord u 0 D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord L) := by
  intro σ d D
  let μ := Measure.pi (fun _ : Fin 3 ↦ Wiener.law)
  let R (j : Fin 3) := sparseProbePhysicalScalarBinRecord 0 t h0t (u j) (v j) σ
  let ρ (j : Fin 3) := ((gaussianReal (u j) 0).prod (gaussianReal 0 (4 * D))).prod
    (bridgeLaw.map (fun β ↦ (σ * Real.sqrt d) • β))
  let z := ENNReal.ofReal (2 * Real.exp (W))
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
    change (d * (v j - u j)) ^ 2 / (2 * (D : ℝ)) ≤ W
    apply (div_le_iff₀ (by positivity : 0 < 2 * (D : ℝ))).mpr
    have hP : d * (v j - u j) ^ 2 ≤ σ ^ 2 * W := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * τ)]
      exact hDrift j
    have h₁ := mul_le_mul_of_nonneg_left hP ht₀.le
    have h₂ := mul_le_mul_of_nonneg_left hLow hW
    rw [mul_pow]
    nlinarith only [h₁, h₂]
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
