import BoseEinstein.StaticProbeSampledShortTime
import BoseEinstein.StaticProbeBoundedHeatSlope

/-! The short-time diagonal of the physical static probe for bounded repulsion. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

open private staticInteractionWeight_memLp from BoseEinstein.StaticProbePathOperator
open private norm_staticFieldHalfOccupation_le from BoseEinstein.SparseFieldPressureCanonical
open private abs_repulsiveExpSlope_le from BoseEinstein.StaticProbeHardSphereDerivative
open private exp_neg_remainder_le from BoseEinstein.SoftPathControl
open private tendsto_sampledStaticFieldOccupation from BoseEinstein.StaticProbeSampledShortTime

noncomputable section

private def sampledBoundedStaticProbeSlope (b : Box) (v : BoundedRepulsion)
    (w : Torus b.side → ℝ) (t : ℝ) (p : WienerSample b) : ℝ :=
  let ω := sampledTrajectory b t p
  softPathWeight b v t ω * ((Real.exp (-t * staticFieldHalfOccupation b w ω) - 1) / t)

private theorem measurable_sampledBoundedStaticProbeSlope (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (t : ℝ) :
    Measurable (sampledBoundedStaticProbeSlope b v w t) :=
  ((measurable_softPathWeight b v t).mul
    (((measurable_staticFieldHalfOccupation b hw).const_mul (-t)).exp.sub_const 1 |>.div_const t)).comp
    (sampledTrajectory_preserving b t).measurable

private theorem abs_sampledBoundedStaticProbeSlope_le (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) (p : WienerSample b) :
    |sampledBoundedStaticProbeSlope b v w t p| ≤ b.particles * C := by
  let ω := sampledTrajectory b t p
  let A := staticFieldHalfOccupation b w ω
  have hA : 0 ≤ A := integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _)
  change |softPathWeight b v t ω * ((Real.exp (-t * A) - 1) / t)| ≤ _
  rw [abs_mul, abs_of_pos (softPathWeight_pos b v t ω)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (softPathWeight_le_one b v ht.le ω)).trans
    ((abs_repulsiveExpSlope_le hA ht).trans (by
      have hBound : ‖A‖ ≤ b.particles * C := norm_staticFieldHalfOccupation_le b hwC ω
      simpa only [Real.norm_of_nonneg hA] using hBound))

private theorem tendsto_sampledBoundedStaticProbeSlope (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (p : WienerSample b)
    (hCont : ∀ i, ContinuousAt w (p.2 i)) :
    Tendsto (fun t ↦ sampledBoundedStaticProbeSlope b v w t p) (𝓝[>] 0)
      (𝓝 (-cutFieldSum b w p.2)) := by
  let A (t : ℝ) := staticFieldHalfOccupation b w (sampledTrajectory b t p)
  let M := (b.particles : ℝ) * C
  have hA (t : ℝ) : 0 ≤ A t := integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _)
  have hB (t : ℝ) : A t ≤ M := by
    have h : ‖A t‖ ≤ M := norm_staticFieldHalfOccupation_le b hwC (sampledTrajectory b t p)
    simpa only [Real.norm_of_nonneg (hA t)] using h
  have hId : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ ↦ (Real.exp (-t * A t) - 1) / t + A t) (𝓝[>] 0) (𝓝 0) := by
    have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(Real.exp (-t * A t) - 1) / t + A t‖ ≤ t * M ^ 2 := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      change 0 < t at ht
      have hEq : (Real.exp (-t * A t) - 1) / t + A t =
          (Real.exp (-(t * A t)) - 1 + t * A t) / t := by field_simp
      rw [hEq, Real.norm_of_nonneg (div_nonneg (by linarith [Real.add_one_le_exp (-(t * A t))]) ht.le)]
      apply (div_le_iff₀ ht).2
      calc
        _ ≤ (t * A t) ^ 2 := exp_neg_remainder_le (mul_nonneg ht.le (hA t))
        _ ≤ (t * M) ^ 2 := pow_le_pow_left₀ (mul_nonneg ht.le (hA t))
          (mul_le_mul_of_nonneg_left (hB t) ht.le) _
        _ = t * M ^ 2 * t := by ring
    exact squeeze_zero_norm' hDom (by simpa only [zero_mul] using hId.mul_const (M ^ 2))
  have hMean : Tendsto A (𝓝[>] 0) (𝓝 (cutFieldSum b w p.2)) :=
    tendsto_sampledStaticFieldOccupation b hw hwC p hCont
  have hExp : Tendsto (fun t ↦ (Real.exp (-t * A t) - 1) / t) (𝓝[>] 0)
      (𝓝 (-cutFieldSum b w p.2)) := by
    simpa only [zero_sub, add_sub_cancel_right] using hR.sub hMean
  obtain ⟨D, _, hD⟩ := (Interaction.bounded v).pairEnergy_bounded b
  let W (t : ℝ) := softPathWeight b v t (sampledTrajectory b t p)
  have hErr : Tendsto (fun t ↦ W t - 1) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hId.mul_const D)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change 0 < t at ht
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (softPathWeight_le_one b v ht.le _))]
    exact one_sub_softPathWeight_le b v ht.le hD _
  have hSoft : Tendsto W (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hErr.add_const (1 : ℝ)
  change Tendsto (fun t ↦ W t * ((Real.exp (-t * A t) - 1) / t)) (𝓝[>] 0)
    (𝓝 (-cutFieldSum b w p.2))
  simpa only [one_mul] using hSoft.mul hExp

private theorem sampledBoundedStaticProbeSlope_memLp (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    MemLp (fun p ↦ (sampledBoundedStaticProbeSlope b v w t p : ℂ)) ∞ (wienerSampleMeasure b) := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    (measurable_sampledBoundedStaticProbeSlope b v hw t)).aestronglyMeasurable (b.particles * C) ?_
  exact Eventually.of_forall (fun p ↦ by
    change ‖(sampledBoundedStaticProbeSlope b v w t p : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_sampledBoundedStaticProbeSlope_le b v hw₀ hwC ht p)

private def sampledBoundedStaticProbeSlopeMultiplier (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    WienerSampleL2 b →L[ℂ] WienerSampleL2 b :=
  boundedRealMultiplication (sampledBoundedStaticProbeSlope b v w t) (sampledBoundedStaticProbeSlope_memLp b v hw hw₀ hwC ht)

private theorem staticProbePathOperator_sub_bounded_labelledHeat_pairing
    (b : Box) (v : BoundedRepulsion) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (f g : ConfigurationL2 b) :
    (⟪f, staticProbePathOperator b (.bounded v) hw hw₀ ht g⟫_ℂ -
      ⟪f, labelledHeat b (.bounded v) t ht g⟫_ℂ) / (t : ℂ) =
    ⟪samplePull b 0 0 f, sampledBoundedStaticProbeSlopeMultiplier b v hw hw₀ hwC ht (samplePull b t 1 g)⟫_ℂ := by
  let U := endpointPull b.particles b.side t 0
  let V := endpointPull b.particles b.side t 1
  let W (ω : ConfigurationPath b.particles b.side) := (staticInteractionWeight b (.bounded v) w t ω).toReal
  let B := boundedRealMultiplication W (staticInteractionWeight_memLp b (.bounded v) hw hw₀ ht)
  let K := softPathMultiplier b v t ht.le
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
  let hQ := sampledBoundedStaticProbeSlope_memLp b v hw hw₀ hwC ht
  have hPath : R H =ᵐ[wienerSampleMeasure b] fun p ↦ H (S p) := samplePathPull_ae b t H
  have hScal := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (Lp.coeFn_smul (t : ℂ)⁻¹ (B (V g) - K (V g)))
  have hSub := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (Lp.coeFn_sub (B (V g)) (K (V g)))
  have hB := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (boundedRealMultiplication_ae W (staticInteractionWeight_memLp b (.bounded v) hw hw₀ ht) (V g))
  have hK := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (softPathMultiplier_ae_eq b v ht.le (V g))
  have hV := (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae
    (endpointPull_ae b.particles b.side t 1 g)
  have hMul := boundedRealMultiplication_ae (sampledBoundedStaticProbeSlope b v w t) hQ (samplePull b t 1 g)
  filter_upwards [hPath, hScal, hSub, hB, hK, hV, hMul, samplePull_ae b t 1 g] with p hp hs hsub hb hk hv hmul hEnd
  change R H p = _
  change H (S p) = _ at hs
  change (B (V g) - K (V g)) (S p) = _ at hsub
  change B (V g) (S p) = _ at hb
  change K (V g) (S p) = _ at hk
  change V g (S p) = _ at hv
  change sampledBoundedStaticProbeSlopeMultiplier b v hw hw₀ hwC ht (samplePull b t 1 g) p = _ at hmul
  rw [hp, hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hb, hk, hv, hmul, hEnd]
  unfold W staticInteractionWeight interactionPathWeight sampledBoundedStaticProbeSlope
    wholePeriodFieldWeight staticFieldHalfWeight
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (softPathWeight_pos b v t (S p)).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change (t : ℂ)⁻¹ * (((softPathWeight b v t (S p) *
      Real.exp (-t * staticFieldHalfOccupation b w (S p)) : ℝ) : ℂ) * g (S p 1) -
        (softPathWeight b v t (S p) : ℂ) * g (S p 1)) =
      ((softPathWeight b v t (S p) *
        ((Real.exp (-t * staticFieldHalfOccupation b w (S p)) - 1) / t) : ℝ) : ℂ) * g (S p 1)
  push_cast
  ring

private theorem tendsto_boundedStaticProbeSlope_fixedSample (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) (f : ConfigurationL2 b) :
    Tendsto (fun t ↦ ∫ p : WienerSample b, sampledBoundedStaticProbeSlope b v w t p * ‖f p.2‖ ^ 2 ∂wienerSampleMeasure b)
      (𝓝[>] 0) (𝓝 (-(∫ X, cutFieldSum b w X * ‖f X‖ ^ 2))) := by
  let μ := wienerSampleMeasure b
  let G (t : ℝ) (p : WienerSample b) := sampledBoundedStaticProbeSlope b v w t p * ‖f p.2‖ ^ 2
  let L (X : Configuration b) := -cutFieldSum b w X * ‖f X‖ ^ 2
  have hL : Measurable L := (measurable_cutFieldSum b hw).neg.mul
    ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2)
  let hS := measurePreserving_snd (μ := coordinateWiener b.particles) (ν := (volume : Measure (Configuration b)))
  have hI : Integrable (fun p : WienerSample b ↦ ‖f p.2‖ ^ 2) μ :=
    ((Lp.memLp f).comp_measurePreserving hS).integrable_norm_pow (by norm_num)
  have hPoint : ∀ᵐ p ∂μ, Tendsto (fun t ↦ G t p) (𝓝[>] 0) (𝓝 (L p.2)) := by
    have hCont' : ∀ᵐ X : Configuration b ∂volume, ∀ i, ContinuousAt w (X i) :=
      ae_all_iff.mpr (fun i ↦
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side))) i).ae hCont)
    filter_upwards [hS.quasiMeasurePreserving.ae hCont'] with p hContP
    exact (tendsto_sampledBoundedStaticProbeSlope b v hw hw₀ hwC p hContP).mul_const _
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ, ‖G t p‖ ≤ b.particles * C * ‖f p.2‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact Eventually.of_forall (fun p ↦ by
      change ‖sampledBoundedStaticProbeSlope b v w t p * ‖f p.2‖ ^ 2‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (sampledBoundedStaticProbeSlope b v w t p),
        Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (abs_sampledBoundedStaticProbeSlope_le b v hw₀ hwC ht p) (sq_nonneg _))
  have hMeas (t : ℝ) : Measurable (G t) := (measurable_sampledBoundedStaticProbeSlope b v hw t).mul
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

/-- The contribution of the external occupation to the bounded-repulsion probe slope. -/
theorem tendsto_staticProbePathOperator_sub_boundedLabelledHeat_formSlope
    (b : Box) (v : BoundedRepulsion) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (f : ConfigurationL2 b) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ((⟪f, staticProbePathOperator b (.bounded v) hw hw₀ ht f⟫_ℂ).re -
        (⟪f, labelledHeat b (.bounded v) t ht f⟫_ℂ).re) / t else 0)
      (𝓝[>] 0) (𝓝 (-(∫ X, cutFieldSum b w X * ‖f X‖ ^ 2))) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hwC 0)
  let U := samplePull b 0 0 f
  let V (t : ℝ) := samplePull b t 1 f
  let M (t : ℝ) := if ht : 0 < t then sampledBoundedStaticProbeSlopeMultiplier b v hw hw₀ hwC ht else 0
  let I (t : ℝ) := ∫ p : WienerSample b, sampledBoundedStaticProbeSlope b v w t p * ‖f p.2‖ ^ 2 ∂wienerSampleMeasure b
  let R := -(∫ X, cutFieldSum b w X * ‖f X‖ ^ 2)
  have hPair (t : ℝ) (ht : 0 < t) : (⟪U, M t (V t)⟫_ℂ).re =
      ((⟪f, staticProbePathOperator b (.bounded v) hw hw₀ ht f⟫_ℂ).re -
        (⟪f, labelledHeat b (.bounded v) t ht f⟫_ℂ).re) / t := by
    unfold M
    rw [dite_eq_left ht, ← staticProbePathOperator_sub_bounded_labelledHeat_pairing b v hw hw₀ hwC ht f f]
    simp only [div_eq_mul_inv, Complex.sub_re, Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hFix (t : ℝ) (ht : 0 < t) : (⟪U, M t U⟫_ℂ).re = I t := by
    have hU : U =ᵐ[wienerSampleMeasure b] fun p ↦ f p.2 := by
      simpa only [U, samplePosition_zero_time] using samplePull_ae b 0 0 f
    have hRep : M t U =ᵐ[wienerSampleMeasure b] fun p ↦ (sampledBoundedStaticProbeSlope b v w t p : ℂ) * U p := by
      unfold M
      rw [dite_eq_left ht]
      exact boundedRealMultiplication_ae _ (sampledBoundedStaticProbeSlope_memLp b v hw hw₀ hwC ht) U
    have hInt := L2.integrable_inner (𝕜 := ℂ) U (M t U)
    change RCLike.re ⟪U, M t U⟫_ℂ = _
    rw [L2.inner_def, ← integral_re hInt]
    apply integral_congr_ae
    filter_upwards [hU, hRep] with p hp hMp
    change RCLike.re ⟪U p, (M t U) p⟫_ℂ = sampledBoundedStaticProbeSlope b v w t p * ‖f p.2‖ ^ 2
    rw [hMp, hp, RCLike.inner_apply]
    have hNorm := Complex.mul_conj' (f p.2)
    change ((sampledBoundedStaticProbeSlope b v w t p : ℂ) * f p.2 * conj (f p.2)).re = _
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
        unfold M sampledBoundedStaticProbeSlopeMultiplier
        rw [dite_eq_left ht]
        exact norm_boundedRealMultiplication_le _ _ (mul_nonneg (Nat.cast_nonneg _) hC)
          (Eventually.of_forall (abs_sampledBoundedStaticProbeSlope_le b v hw₀ hwC ht))
      calc
        _ ≤ ‖⟪U, M t (V t - U)⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖U‖ * ‖M t (V t - U)‖ := norm_inner_le_norm _ _
        _ ≤ ‖U‖ * (‖M t‖ * ‖V t - U‖) := mul_le_mul_of_nonneg_left ((M t).le_opNorm _) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _)
    exact squeeze_zero_norm' hBound (by simpa only [mul_zero] using hPullLimit.const_mul (‖U‖ * (b.particles * C)))
  have hI : Tendsto I (𝓝[>] 0) (𝓝 R) := tendsto_boundedStaticProbeSlope_fixedSample b v hw hCont hw₀ hwC f
  have h := hErr.add hI
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  rw [sub_add_cancel, dite_eq_left ht, hPair t ht]

/-- The right derivative of the bounded physical probe diagonal has energy
bounded by the unperturbed quadratic form plus the exact cut occupation. -/
theorem exists_hasDerivWithinAt_staticProbePathDiagonal_bounded_of_aeContinuousAt
    (b : Box) (v : BoundedRepulsion) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (u : hilbertFormDomain b (.bounded v)) :
    let ψ := formEmbedding b (.bounded v) u
    ∃ e ∈ Icc 0 (quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val)),
      HasDerivWithinAt (staticProbePathDiagonal b (.bounded v) hw hw₀ ψ)
        (-(e + ∫ X, cutFieldSum b w X * ‖ψ.val X‖ ^ 2)) (Ici 0) 0 := by
  intro ψ
  let f := ψ.val
  let F := staticProbePathDiagonal b (.bounded v) hw hw₀ ψ
  let P := ∫ X, cutFieldSum b w X * ‖f X‖ ^ 2
  obtain ⟨e, he, hBase⟩ := exists_tendsto_boundedLabelledHeat_formSlope b v u
  have hNonpos : -e ≤ 0 := by
    apply le_of_tendsto hBase
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change 0 < t at ht
    rw [dite_eq_left ht]
    apply div_nonpos_of_nonpos_of_nonneg _ ht.le
    apply sub_nonpos.mpr
    have hNorm := (labelledHeat b (.bounded v) t ht).le_opNorm f
    have hContract : ‖labelledHeat b (.bounded v) t ht‖ ≤ 1 :=
      softPathTransition_norm_le b v ht.le
    calc
      _ ≤ ‖⟪f, labelledHeat b (.bounded v) t ht f⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖labelledHeat b (.bounded v) t ht f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖labelledHeat b (.bounded v) t ht‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
      _ ≤ ‖f‖ ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hContract) (norm_nonneg _)
  refine ⟨e, ⟨neg_nonpos.mp hNonpos, he⟩, ?_⟩
  have hProbe := tendsto_staticProbePathOperator_sub_boundedLabelledHeat_formSlope b v hw hCont hw₀ hwC f
  have hInterval : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    change 0 ≤ t ∧ t ≠ 0 ↔ 0 < t
    exact ⟨fun h ↦ lt_of_le_of_ne h.1 h.2.symm, fun h ↦ ⟨h.le, h.ne'⟩⟩
  change HasDerivWithinAt F (-(e + P)) (Ici 0) 0
  rw [hasDerivWithinAt_iff_tendsto_slope, hInterval, neg_add]
  refine (hBase.add hProbe).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  simp only [dite_eq_left ht, slope_def_module, sub_zero, smul_eq_mul]
  have hZero : F 0 = ‖f‖ ^ 2 := by simp only [F, staticProbePathDiagonal, lt_irrefl, dite_false]; rfl
  have hPos : F t = (⟪f, staticProbePathOperator b (.bounded v) hw hw₀ ht f⟫_ℂ).re :=
    staticProbePathDiagonal_eq_inner b (.bounded v) hw hw₀ hwC ψ ht
  rw [hZero, hPos]
  let U := (⟪f, labelledHeat b (.bounded v) t ht f⟫_ℂ).re
  let V := (⟪f, staticProbePathOperator b (.bounded v) hw hw₀ ht f⟫_ℂ).re
  change (U - ‖f‖ ^ 2) / t + (V - U) / t = t⁻¹ * (V - ‖f‖ ^ 2)
  ring

end
end BoseEinstein
