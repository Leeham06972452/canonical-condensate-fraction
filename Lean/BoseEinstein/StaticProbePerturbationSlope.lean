import BoseEinstein.StaticProbeSampledShortTime

/-! The static probe contributes its actual occupation to the hard-sphere form. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

open private staticInteractionWeight_memLp from BoseEinstein.StaticProbePathOperator

noncomputable section

private theorem sampledStaticProbeSlope_memLp (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hC : 0 ≤ C) (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    MemLp (fun p ↦ (sampledStaticProbeSlope b a w t p : ℂ)) ∞ (wienerSampleMeasure b) := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    (measurable_sampledStaticProbeSlope b a hw t)).aestronglyMeasurable (b.particles * C) ?_
  exact Eventually.of_forall (fun p ↦ by
    change ‖(sampledStaticProbeSlope b a w t p : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_sampledStaticProbeSlope_le b a hw₀ hC hwC ht p)

private def sampledStaticProbeSlopeMultiplier (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hC : 0 ≤ C) (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    WienerSampleL2 b →L[ℂ] WienerSampleL2 b :=
  boundedRealMultiplication (sampledStaticProbeSlope b a w t) (sampledStaticProbeSlope_memLp b a hw hw₀ hC hwC ht)

private theorem staticProbePathOperator_sub_hardSphere_labelledHeat_pairing
    (b : Box) (a : {a : ℝ // 0 < a}) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (f g : ConfigurationL2 b) :
    (⟪f, staticProbePathOperator b (.hardSphere a) hw hw₀ ht g⟫_ℂ -
      ⟪f, labelledHeat b (.hardSphere a) t ht g⟫_ℂ) / (t : ℂ) =
    ⟪samplePull b 0 0 f, sampledStaticProbeSlopeMultiplier b a hw hw₀ hC hwC ht (samplePull b t 1 g)⟫_ℂ := by
  let U := endpointPull b.particles b.side t 0
  let V := endpointPull b.particles b.side t 1
  let W (ω : ConfigurationPath b.particles b.side) := (staticInteractionWeight b (.hardSphere a) w t ω).toReal
  let B := boundedRealMultiplication W (staticInteractionWeight_memLp b (.hardSphere a) hw hw₀ ht)
  let K := avoidanceMultiplier b.particles b.side a.val t
  change (⟪f, U.toContinuousLinearMap.adjoint (B (V g))⟫_ℂ -
    ⟪f, U.toContinuousLinearMap.adjoint (K (V g))⟫_ℂ) / (t : ℂ) = _
  rw [← inner_sub_right, div_eq_inv_mul, ← inner_smul_right, ← map_sub, ← map_smul,
    ContinuousLinearMap.adjoint_inner_right, ← (samplePathPull b t).inner_map_map]
  change ⟪samplePathPull b t (endpointPull b.particles b.side t 0 f), _⟫_ℂ = _
  rw [samplePathPull_endpointPull, samplePull_initial]
  congr 1
  apply Lp.ext
  let R := samplePathPull b t
  let H := (t : ℂ)⁻¹ • (B (V g) - K (V g))
  let S := sampledTrajectory b t
  let hQ := sampledStaticProbeSlope_memLp b a hw hw₀ hC hwC ht
  have hPath : R H =ᵐ[wienerSampleMeasure b] fun p ↦ H (S p) := samplePathPull_ae b t H
  have hScal := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (Lp.coeFn_smul (t : ℂ)⁻¹ (B (V g) - K (V g)))
  have hSub := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (Lp.coeFn_sub (B (V g)) (K (V g)))
  have hB := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (boundedRealMultiplication_ae W (staticInteractionWeight_memLp b (.hardSphere a) hw hw₀ ht) (V g))
  have hK := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (avoidanceMultiplier_ae b.particles b.side a.val t (V g))
  have hV := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (endpointPull_ae b.particles b.side t 1 g)
  have hMul := boundedRealMultiplication_ae (sampledStaticProbeSlope b a w t) hQ (samplePull b t 1 g)
  filter_upwards [hPath, hScal, hSub, hB, hK, hV, hMul, samplePull_ae b t 1 g] with p hp hs hsub hb hk hv hmul hEnd
  change R H p = _
  change H (S p) = _ at hs
  change (B (V g) - K (V g)) (S p) = _ at hsub
  change B (V g) (S p) = _ at hb
  change K (V g) (S p) = _ at hk
  change V g (S p) = _ at hv
  change sampledStaticProbeSlopeMultiplier b a hw hw₀ hC hwC ht (samplePull b t 1 g) p = _ at hmul
  rw [hp, hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hb, hk, hv, hmul, hEnd]
  unfold W staticInteractionWeight interactionPathWeight sampledStaticProbeSlope
    wholePeriodFieldWeight staticFieldHalfWeight
  change (t : ℂ)⁻¹ *
      (((((staysAllowed b.particles b.side a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) (S p)) *
        ENNReal.ofReal (Real.exp (-t * staticFieldHalfOccupation b w (S p)))).toReal : ℂ) * g (S p 1) -
        (staysAllowed b.particles b.side a.val).indicator (V g) (S p)) =
      (((staysAllowed b.particles b.side a.val).indicator (fun ω ↦
        (Real.exp (-t * staticFieldHalfOccupation b w ω) - 1) / t) (S p) : ℝ) : ℂ) * g (S p 1)
  change V g (S p) = g (S p 1) at hv
  by_cases h : S p ∈ staysAllowed b.particles b.side a.val
  · simp only [Set.indicator_of_mem h, one_mul, hv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · simp only [Set.indicator_of_notMem h, zero_mul, ENNReal.toReal_zero, Complex.ofReal_zero, sub_self, mul_zero]

private theorem tendsto_staticProbeSlope_fixedSample (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hC : 0 ≤ C) (hwC : ∀ x, |w x| ≤ C) (ψ : HardSphereL2 b a.val) :
    let f := ψ.val.val
    Tendsto (fun t ↦ ∫ p : WienerSample b, sampledStaticProbeSlope b a w t p * ‖f p.2‖ ^ 2 ∂wienerSampleMeasure b)
      (𝓝[>] 0) (𝓝 (-(∫ X, cutFieldSum b w X * ‖f X‖ ^ 2))) := by
  intro f
  let μ := wienerSampleMeasure b
  let G (t : ℝ) (p : WienerSample b) := sampledStaticProbeSlope b a w t p * ‖f p.2‖ ^ 2
  let L (X : Configuration b) := -cutFieldSum b w X * ‖f X‖ ^ 2
  have hL : Measurable L := (measurable_cutFieldSum b hw).neg.mul
    ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2)
  let hS := measurePreserving_snd (μ := coordinateWiener b.particles) (ν := (volume : Measure (Configuration b)))
  have hI : Integrable (fun p : WienerSample b ↦ ‖f p.2‖ ^ 2) μ :=
    ((Lp.memLp f).comp_measurePreserving hS).integrable_norm_pow (by norm_num)
  have hF := (mem_hardSphereSubmodule b a.val ψ.val).mp ψ.property
  have hPoint : ∀ᵐ p ∂μ, Tendsto (fun t ↦ G t p) (𝓝[>] 0) (𝓝 (L p.2)) := by
    have hCont' : ∀ᵐ X : Configuration b ∂volume, ∀ i, ContinuousAt w (X i) :=
      ae_all_iff.mpr (fun i ↦
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side))) i).ae hCont)
    filter_upwards [hS.quasiMeasurePreserving.ae hF, hS.quasiMeasurePreserving.ae hCont'] with p hp hContP
    by_cases ha : p.2 ∈ allowed b.particles b.side a.val
    · exact (tendsto_sampledStaticProbeSlope_of_allowed_of_continuousAt b a hw hw₀ hwC ha hContP).mul_const _
    · rw [HardSphereCompatibility.allowed_eq b a] at ha
      have hz : f p.2 = 0 := hp ha
      simp only [G, L, hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
      exact tendsto_const_nhds
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ, ‖G t p‖ ≤ b.particles * C * ‖f p.2‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact Eventually.of_forall (fun p ↦ by
      change ‖sampledStaticProbeSlope b a w t p * ‖f p.2‖ ^ 2‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (sampledStaticProbeSlope b a w t p),
        Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (abs_sampledStaticProbeSlope_le b a hw₀ hC hwC ht p) (sq_nonneg _))
  have hMeas (t : ℝ) : Measurable (G t) := (measurable_sampledStaticProbeSlope b a hw t).mul
    (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).norm.pow_const 2)
  have h := tendsto_integral_filter_of_dominated_convergence (f := fun p ↦ L p.2) (F := G)
    (fun p ↦ b.particles * C * ‖f p.2‖ ^ 2) (Eventually.of_forall (fun t ↦ (hMeas t).aestronglyMeasurable))
    hDom (hI.const_mul _) hPoint
  have he : (∫ p : WienerSample b, L p.2 ∂μ) = -(∫ X, cutFieldSum b w X * ‖f X‖ ^ 2) := by
    have hMap := integral_map (μ := (coordinateWiener b.particles).prod volume)
      hS.measurable.aemeasurable hL.aestronglyMeasurable
    rw [hS.map_eq] at hMap
    rw [← hMap]
    simp only [L, neg_mul, integral_neg]
  rwa [he] at h

/-- The potential contribution to the right derivative of the physical
repulsive static probe semigroup on a hard-sphere configuration state. -/
theorem tendsto_staticProbePathOperator_sub_labelledHeat_formSlope
    (b : Box) (a : {a : ℝ // 0 < a}) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ x, |w x| ≤ C)
    (ψ : HardSphereL2 b a.val) :
    let f := ψ.val.val
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ((⟪f, staticProbePathOperator b (.hardSphere a) hw hw₀ ht f⟫_ℂ).re -
        (⟪f, labelledHeat b (.hardSphere a) t ht f⟫_ℂ).re) / t else 0)
      (𝓝[>] 0) (𝓝 (-(∫ X, cutFieldSum b w X * ‖f X‖ ^ 2))) := by
  intro f
  let U := samplePull b 0 0 f
  let V (t : ℝ) := samplePull b t 1 f
  let M (t : ℝ) := if ht : 0 < t then sampledStaticProbeSlopeMultiplier b a hw hw₀ hC hwC ht else 0
  let I (t : ℝ) := ∫ p : WienerSample b, sampledStaticProbeSlope b a w t p * ‖f p.2‖ ^ 2 ∂wienerSampleMeasure b
  let R := -(∫ X, cutFieldSum b w X * ‖f X‖ ^ 2)
  have hPair (t : ℝ) (ht : 0 < t) : (⟪U, M t (V t)⟫_ℂ).re =
      ((⟪f, staticProbePathOperator b (.hardSphere a) hw hw₀ ht f⟫_ℂ).re -
        (⟪f, labelledHeat b (.hardSphere a) t ht f⟫_ℂ).re) / t := by
    unfold M
    rw [dite_eq_left ht, ← staticProbePathOperator_sub_hardSphere_labelledHeat_pairing b a hw hw₀ hC hwC ht f f]
    simp only [div_eq_mul_inv, Complex.sub_re, Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hFix (t : ℝ) (ht : 0 < t) : (⟪U, M t U⟫_ℂ).re = I t := by
    have hU : U =ᵐ[wienerSampleMeasure b] fun p ↦ f p.2 := by
      simpa only [U, samplePosition_zero_time] using samplePull_ae b 0 0 f
    have hRep : M t U =ᵐ[wienerSampleMeasure b] fun p ↦ (sampledStaticProbeSlope b a w t p : ℂ) * U p := by
      unfold M
      rw [dite_eq_left ht]
      exact boundedRealMultiplication_ae _ (sampledStaticProbeSlope_memLp b a hw hw₀ hC hwC ht) U
    have hInt := L2.integrable_inner (𝕜 := ℂ) U (M t U)
    change RCLike.re ⟪U, M t U⟫_ℂ = _
    rw [L2.inner_def, ← integral_re hInt]
    apply integral_congr_ae
    filter_upwards [hU, hRep] with p hp hMp
    change RCLike.re ⟪U p, (M t U) p⟫_ℂ = sampledStaticProbeSlope b a w t p * ‖f p.2‖ ^ 2
    rw [hMp, hp, RCLike.inner_apply]
    have hNorm := Complex.mul_conj' (f p.2)
    change ((sampledStaticProbeSlope b a w t p : ℂ) * f p.2 * conj (f p.2)).re = _
    rw [mul_assoc, hNorm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hVN : V 0 = U := by
    apply Lp.ext
    filter_upwards [samplePull_ae b 0 1 f, samplePull_ae b 0 0 f] with p hV hU
    simp only [V, U, hV, hU, samplePosition_zero_time]
  have hPullLimit : Tendsto (fun t ↦ ‖V t - U‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub : Continuous (fun t ↦ V t - U) := (continuous_samplePull b 1 f).sub continuous_const
    have h := (hsub.norm.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)
    change Tendsto (fun t ↦ ‖V t - U‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖V 0 - U‖) at h
    simpa only [hVN, sub_self, norm_zero] using h
  have hErr : Tendsto (fun t ↦ (⟪U, M t (V t)⟫_ℂ).re - I t) (𝓝[>] 0) (𝓝 0) := by
    have hBound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(⟪U, M t (V t)⟫_ℂ).re - I t‖ ≤
        (‖U‖ * ((b.particles : ℝ) * C)) * ‖V t - U‖ := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      change 0 < t at ht
      rw [← hFix t ht]
      rw [← Complex.sub_re, ← inner_sub_right, ← map_sub]
      have hM : ‖M t‖ ≤ b.particles * C := by
        unfold M sampledStaticProbeSlopeMultiplier
        rw [dite_eq_left ht]
        exact norm_boundedRealMultiplication_le _ _ (mul_nonneg (Nat.cast_nonneg _) hC)
          (Eventually.of_forall (abs_sampledStaticProbeSlope_le b a hw₀ hC hwC ht))
      calc
        _ ≤ ‖⟪U, M t (V t - U)⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖U‖ * ‖M t (V t - U)‖ := norm_inner_le_norm _ _
        _ ≤ ‖U‖ * (‖M t‖ * ‖V t - U‖) := mul_le_mul_of_nonneg_left ((M t).le_opNorm _) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _)
    exact squeeze_zero_norm' hBound (by simpa only [mul_zero] using hPullLimit.const_mul (‖U‖ * (b.particles * C)))
  have hI : Tendsto I (𝓝[>] 0) (𝓝 R) := tendsto_staticProbeSlope_fixedSample b a hw hCont hw₀ hC hwC ψ
  have h := hErr.add hI
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  rw [sub_add_cancel, dite_eq_left ht, hPair t ht]

/-- The actual tilted hard-sphere heat diagonal has right derivative given
by the sum of the hard-sphere quadratic energy and the physical field
occupation. -/
theorem hasDerivWithinAt_staticProbePathDiagonal_hardSphere_of_aeContinuousAt
    (b : Box) (a : {a : ℝ // 0 < a}) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (u : hilbertFormDomain b (.hardSphere a)) :
    let ψ := formEmbedding b (.hardSphere a) u
    HasDerivWithinAt (staticProbePathDiagonal b (.hardSphere a) hw hw₀ ψ)
      (-(quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) + ∫ X, cutFieldSum b w X * ‖ψ.val X‖ ^ 2))
      (Ici 0) 0 := by
  intro ψ
  let f := ψ.val
  let F := staticProbePathDiagonal b (.hardSphere a) hw hw₀ ψ
  let Q := quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val)
  let P := ∫ X, cutFieldSum b w X * ‖f X‖ ^ 2
  have hC : 0 ≤ C := (abs_nonneg _).trans (hwC 0)
  have hBase := tendsto_hardSphereLabelledHeat_formSlope b a u
  have hProbe := tendsto_staticProbePathOperator_sub_labelledHeat_formSlope b a hw hCont hw₀ hC hwC (hardSphereFormEmbedding b a u)
  have hInterval : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    change 0 ≤ t ∧ t ≠ 0 ↔ 0 < t
    exact ⟨fun h ↦ lt_of_le_of_ne h.1 h.2.symm, fun h ↦ ⟨h.le, h.ne'⟩⟩
  change HasDerivWithinAt F (-(Q + P)) (Ici 0) 0
  rw [hasDerivWithinAt_iff_tendsto_slope, hInterval]
  rw [neg_add]
  refine (hBase.add hProbe).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  simp only [dite_eq_left ht, slope_def_module, sub_zero, smul_eq_mul]
  have hZero : F 0 = ‖f‖ ^ 2 := by simp only [F, staticProbePathDiagonal, lt_irrefl, dite_false]; rfl
  have hPos : F t = (⟪f, staticProbePathOperator b (.hardSphere a) hw hw₀ ht f⟫_ℂ).re :=
    staticProbePathDiagonal_eq_inner b (.hardSphere a) hw hw₀ hwC ψ ht
  rw [hZero, hPos]
  let U := (⟪f, labelledHeat b (.hardSphere a) t ht f⟫_ℂ).re
  let V := (⟪f, staticProbePathOperator b (.hardSphere a) hw hw₀ ht f⟫_ℂ).re
  change (U - ‖f‖ ^ 2) / t + (V - U) / t = t⁻¹ * (V - ‖f‖ ^ 2)
  ring

theorem hasDerivWithinAt_staticProbePathDiagonal_hardSphere
    (b : Box) (a : {a : ℝ // 0 < a}) {w : Torus b.side → ℝ} (hw : Continuous w)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (u : hilbertFormDomain b (.hardSphere a)) :
    let ψ := formEmbedding b (.hardSphere a) u
    HasDerivWithinAt (staticProbePathDiagonal b (.hardSphere a) hw.measurable hw₀ ψ)
      (-(quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) + ∫ X, cutFieldSum b w X * ‖ψ.val X‖ ^ 2))
      (Ici 0) 0 :=
  hasDerivWithinAt_staticProbePathDiagonal_hardSphere_of_aeContinuousAt b a hw.measurable
    (Eventually.of_forall (fun _ ↦ hw.continuousAt)) hw₀ hwC u

end
end BoseEinstein
