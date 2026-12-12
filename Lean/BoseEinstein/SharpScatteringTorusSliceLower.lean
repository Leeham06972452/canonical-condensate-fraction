import BoseEinstein.SharpScatteringPairFormSlice
import BoseEinstein.BoundedRepulsionScattering
import BoseEinstein.SharpScatteringFourierMomentBridge

/-!
# The sharp local scattering estimate on a torus slice

On every isolated ball, the radial profile is used only at radii in the
shell. Disjoint balls charge the local gradients to one torus gradient,
while periodization bounds the local pair terms by the directed interaction.
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Classical ContDiff
noncomputable section

private theorem sq_norm_integral_le_integral_sq_norm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℂ}
    (hF : Integrable F μ) (hSq : Integrable (fun x ↦ ‖F x‖ ^ 2) μ) :
    ‖∫ x, F x ∂μ‖ ^ 2 ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have hConv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm F) 2).trans
    (hConv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_Ici
      (Eventually.of_forall fun x ↦ norm_nonneg (F x)) hF.norm hSq)

/-- The energy in the outer ball bounds the squared shell average.
Every radius carrying weight must exceed the scattering length. -/
theorem scatteringComplexPositionEnergy_ball_ge_averaged_of_ae_profile {V : ℝ → ℝ} {w : Position → ℂ}
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a R C : ℝ}
    (ha : 0 ≤ a) (hV : ∀ r, 0 ≤ V r) (hMeas : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C)
    (hw : ContDiff ℝ 1 w) (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R ∧ HasNormalizedScatteringProfile V a r)
    (hInt : Integrable (fun p : ℝ × sphere (0 : Position) 1 ↦ w (p.1 • (p.2 : Position)))
      (μr.prod positionSphereProbability))
    (hIntSq : Integrable (fun p : ℝ × sphere (0 : Position) 1 ↦ ‖w (p.1 • (p.2 : Position))‖ ^ 2)
      (μr.prod positionSphereProbability)) :
    a * ‖∫ p : ℝ × sphere (0 : Position) 1, w (p.1 • (p.2 : Position)) ∂μr.prod positionSphereProbability‖ ^ 2 ≤
      ∫ x in ball (0 : Position) R, scatteringComplexPositionEnergyDensity V w x := by
  let E := scatteringComplexPositionEnergyDensity V w
  let I := ∫ x in ball (0 : Position) R, E x
  let G (p : ℝ × sphere (0 : Position) 1) := ‖w (p.1 • (p.2 : Position))‖ ^ 2
  have hIntE : IntegrableOn E (ball (0 : Position) R) volume :=
    integrableOn_scatteringComplexPositionEnergyDensity hMeas hBound hw
  have hPoint : ∀ᵐ r ∂μr, a * (∫ s, G (r, s) ∂positionSphereProbability) ≤ I := by
    filter_upwards [hSupp] with r hr
    rcases hr.2.2 with ⟨f, J, hf, hJ, hFlux, hODE, hEnd, hOrigin, hCoeff⟩
    have hr₀ : 0 < r := ha.trans_lt hr.1
    have hBall := scatteringComplexPositionEnergy_ball_ge_surface hr₀.le hV hMeas hBound hw
      hf hJ hFlux hODE hEnd hOrigin hCoeff
    have hDen : 0 < 1 - a / r := sub_pos.2 ((div_lt_one hr₀).2 hr.1)
    have hA : a ≤ a / (1 - a / r) := by
      apply (le_div_iff₀ hDen).2
      calc
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg ha hr₀.le)) ha
        _ = a := mul_one _
    have hM : (∫ x in ball (0 : Position) r, E x) ≤ I :=
      setIntegral_mono_set hIntE
        (Eventually.of_forall (scatteringComplexPositionEnergyDensity_nonneg hV w))
        (Eventually.of_forall fun _ hx ↦ ball_subset_ball hr.2.1 hx)
    rw [integral_positionSphereProbability]
    exact ((mul_le_mul_of_nonneg_right hA
      (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))).trans hBall).trans hM
  have h := integral_mono_ae (hIntSq.integral_prod_left.const_mul a) (integrable_const I) hPoint
  rw [integral_const_mul, integral_const, probReal_univ, one_smul, ← integral_prod _ hIntSq] at h
  exact (mul_le_mul_of_nonneg_left (sq_norm_integral_le_integral_sq_norm hInt hIntSq) ha).trans h

private def scatterShellPoint (p : ℝ × sphere (0 : Position) 1) : Position :=
  p.1 • (p.2 : Position)

private theorem continuous_scatterShellPoint : Continuous scatterShellPoint := by
  unfold scatterShellPoint
  fun_prop

private def scatteringSphereAntipode (s : sphere (0 : Position) 1) :
    sphere (0 : Position) 1 :=
  ⟨-(s : Position), by
    rw [mem_sphere, dist_zero_right, norm_neg]
    exact norm_eq_of_mem_sphere s⟩

open scoped Pointwise in
private theorem measurePreserving_scatteringSphereAntipode :
    MeasurePreserving scatteringSphereAntipode positionSphereProbability positionSphereProbability := by
  have hm : Measurable scatteringSphereAntipode :=
    (measurable_subtype_coe.neg).subtype_mk
  have hsphere : positionSphereMeasure.map scatteringSphereAntipode = positionSphereMeasure := by
    ext t ht
    rw [Measure.map_apply hm ht, positionSphereMeasure,
      Measure.toSphere_apply' _ (hm ht), Measure.toSphere_apply' _ ht]
    have hCone : Ioo (0 : ℝ) 1 • ((↑) '' (scatteringSphereAntipode ⁻¹' t)) =
        (Neg.neg : Position → Position) ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' t)) := by
      ext x
      constructor
      · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, hx⟩
        refine ⟨r, hr, _, ⟨scatteringSphereAntipode s, hs, rfl⟩, ?_⟩
        change r • (s : Position) = x at hx
        change r • (-(s : Position)) = -x
        rw [smul_neg, hx]
      · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, hx⟩
        refine ⟨r, hr, _, ⟨scatteringSphereAntipode s, ?_, rfl⟩, ?_⟩
        · change scatteringSphereAntipode (scatteringSphereAntipode s) ∈ t
          rwa [show scatteringSphereAntipode (scatteringSphereAntipode s) = s from
            Subtype.ext (neg_neg _)]
        · change r • (s : Position) = -x at hx
          change r • (-(s : Position)) = x
          rw [smul_neg, hx, neg_neg]
    rw [hCone, Measure.measure_preimage_neg]
  exact ⟨hm, by rw [positionSphereProbability, Measure.map_smul _ hm.aemeasurable, hsphere]⟩

/-- The first moment of the shell law vanishes by antipodal symmetry. -/
theorem integral_scatteringShellLaw_position_eq_zero (μr : Measure ℝ)
    [IsProbabilityMeasure μr] : (∫ x : Position, x ∂scatteringShellLaw μr) = 0 := by
  let μ := scatteringShellLaw μr
  have hProd := (MeasurePreserving.id μr).prod measurePreserving_scatteringSphereAntipode
  have hComp : (Neg.neg : Position → Position) ∘ scatterShellPoint =
      scatterShellPoint ∘ Prod.map id scatteringSphereAntipode := by
    funext p
    change -(p.1 • (p.2 : Position)) = p.1 • (-(p.2 : Position))
    rw [smul_neg]
  have hInv : μ.map Neg.neg = μ := by
    change (((μr.prod positionSphereProbability).map scatterShellPoint).map Neg.neg) =
      (μr.prod positionSphereProbability).map scatterShellPoint
    rw [Measure.map_map measurable_neg continuous_scatterShellPoint.measurable, hComp,
      ← Measure.map_map continuous_scatterShellPoint.measurable hProd.measurable, hProd.map_eq]
  have h := integral_map (μ := μ) (f := fun x : Position ↦ x)
    measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
  rw [hInv, integral_neg] at h
  have hTwo : (2 : ℝ) • (∫ x : Position, x ∂μ) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

private theorem scatteringShellLaw_ae_mem_closedBall {μr : Measure ℝ} [IsProbabilityMeasure μr]
    {a R : ℝ} (ha : 0 ≤ a) (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R) :
    ∀ᵐ x ∂scatteringShellLaw μr, x ∈ closedBall (0 : Position) R := by
  change ∀ᵐ x ∂(μr.prod positionSphereProbability).map scatterShellPoint, x ∈ closedBall (0 : Position) R
  refine (ae_map_iff continuous_scatterShellPoint.measurable.aemeasurable
    (p := fun x : Position ↦ x ∈ closedBall (0 : Position) R) measurableSet_closedBall).2 ?_
  have hProd : ∀ᵐ p ∂μr.prod positionSphereProbability, a < p.1 ∧ p.1 ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae hSupp
  filter_upwards [hProd] with p hp
  rw [mem_closedBall, dist_zero_right, scatterShellPoint, norm_smul,
    norm_eq_of_mem_sphere p.2, mul_one, Real.norm_of_nonneg (ha.trans hp.1.le)]
  exact hp.2

private theorem integrable_scatteringShellLaw_of_continuous {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a R : ℝ} (ha : 0 ≤ a)
    (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R) {G : Position → E} (hG : Continuous G) :
    Integrable G (scatteringShellLaw μr) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Position) R).image hG).isBounded.exists_norm_le
  refine (integrable_const C).mono' hG.measurable.aestronglyMeasurable ?_
  filter_upwards [scatteringShellLaw_ae_mem_closedBall ha hSupp] with x hx
  exact hC (G x) (mem_image_of_mem G hx)

/-- Local scattering after both replacements. The kinetic energy
is that of the high wave, and the potential acts on the full wave. -/
theorem scatteringFrozenWave_slice_ge_averaged_of_ae_profile {V : ℝ → ℝ} {H F : Position → ℂ}
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a R r₀ C M₁ M₂ ε : ℝ}
    (ha : 0 ≤ a) (hr₀ : 0 ≤ r₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hV : ∀ r, 0 ≤ V r) (hMeas : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C)
    (hRange : ∀ r, r₀ < r → V r = 0)
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 2 F)
    (hGrad : ∀ x ∈ closedBall (0 : Position) r₀, ‖fderiv ℝ F x‖ ≤ M₁)
    (hM₂ : 0 ≤ M₂)
    (hHess : ∀ x ∈ closedBall (0 : Position) R, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M₂)
    (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R ∧ HasNormalizedScatteringProfile V a r)
    (hCenter : (∫ x : Position, x ∂scatteringShellLaw μr) = 0) :
    let K (x : Position) := rescaledKineticCoefficient *
      ∑ j, ‖fderiv ℝ H x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2
    let Q (x : Position) := V ‖x‖ / 2
    let A := ∫ x, H x + F x ∂scatteringShellLaw μr
    (1 - ε) ^ 2 * a * ‖A‖ ^ 2 -
      ((1 - ε) / ε) * ((M₁ * r₀) ^ 2 * (∫ x in ball (0 : Position) R, Q x) +
        (1 - ε) * a * (M₂ * R ^ 2) ^ 2) ≤
      ∫ x in ball (0 : Position) R, (1 - ε) * K x + Q x * ‖H x + F x‖ ^ 2 := by
  let K (x : Position) := rescaledKineticCoefficient *
    ∑ j, ‖fderiv ℝ H x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2
  let Q (x : Position) := V ‖x‖ / 2
  let W (x : Position) := H x + F 0
  let ψ (x : Position) := H x + F x
  have hAnnulus : ∀ᵐ r ∂μr, a < r ∧ r ≤ R := hSupp.mono fun _ hr ↦ ⟨hr.1, hr.2.1⟩
  let ν := scatteringShellLaw μr
  let μ := (volume : Measure Position).restrict (ball (0 : Position) R)
  have hKc : Continuous K := continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    (((hH.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2))
  have hK : Integrable K μ :=
    (hKc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Position) R)).mono_set
      ball_subset_closedBall
  have hQm : Measurable Q := (hMeas.comp continuous_norm.measurable).div_const 2
  have hQb (x : Position) : ‖Q x‖ ≤ C / 2 := by
    dsimp only [Q]
    rw [norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact div_le_div_of_nonneg_right (hBound ‖x‖) (by norm_num)
  have hWeighted {G : Position → ℝ} (hG : Continuous G) : Integrable (fun x ↦ Q x * G x) μ :=
    (integrableOn_bounded_mul_of_isCompact (isCompact_closedBall (0 : Position) R) hQm hQb hG).mono_set
      ball_subset_closedBall
  have hQ : Integrable Q μ := by simpa only [mul_one] using hWeighted (@continuous_const Position ℝ _ _ 1)
  have hw : ContDiff ℝ 1 W := hH.add contDiff_const
  have hψc : Continuous ψ := hH.continuous.add hF.continuous
  have hPos : 0 ≤ᵐ[μ] Q := Eventually.of_forall fun x ↦ div_nonneg (hV ‖x‖) (by norm_num)
  have hNear : ∀ᵐ x ∂μ, Q x ≠ 0 → ‖ψ x - W x‖ ≤ M₁ * r₀ := by
    refine Eventually.of_forall fun x hx ↦ ?_
    have hx₀ : ‖x‖ ≤ r₀ := le_of_not_gt fun hx' ↦ hx (by dsimp only [Q]; rw [hRange ‖x‖ hx', zero_div])
    have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hGrad 0 (mem_closedBall_self hr₀))
    rw [norm_sub_rev]
    exact (norm_frozenWave_sub_original_le_gradient (H := H)
      (hF.differentiable (by norm_num)) hr₀ hGrad (by rwa [mem_closedBall, dist_zero_right])).trans
      (mul_le_mul_of_nonneg_left hx₀ hM₁)
  have hIntRealShell {G : Position → ℝ} (hG : Continuous G) : Integrable G ν :=
    integrable_scatteringShellLaw_of_continuous ha hAnnulus hG
  have hIntComplexShell {G : Position → ℂ} (hG : Continuous G) : Integrable G ν :=
    integrable_scatteringShellLaw_of_continuous ha hAnnulus hG
  have hAvg : ‖(∫ x, W x ∂ν) - (∫ x, ψ x ∂ν)‖ ≤ M₂ * R ^ 2 := by
    have h := norm_average_sub_center_le_hessian hF hM₂ hHess (scatteringShellLaw_ae_mem_closedBall ha hAnnulus)
      (integrable_scatteringShellLaw_of_continuous ha hAnnulus continuous_id) (hIntComplexShell hF.continuous) hCenter
    have hH₁ := hIntComplexShell hH.continuous
    rw [show (∫ x, W x ∂ν) = (∫ x, H x ∂ν) + F 0 by
      rw [show W = fun x ↦ H x + F 0 by rfl, integral_add hH₁ (integrable_const _),
        integral_const, probReal_univ, one_smul]]
    rw [show (∫ x, ψ x ∂ν) = (∫ x, H x ∂ν) + ∫ x, F x ∂ν from
      integral_add hH₁ (hIntComplexShell hF.continuous), add_sub_add_left_eq_sub, norm_sub_rev]
    exact h
  have hScat := scatteringComplexPositionEnergy_ball_ge_averaged_of_ae_profile ha hV hMeas hBound hw hSupp
    ((hIntComplexShell hw.continuous).comp_measurable continuous_scatterShellPoint.measurable)
    ((hIntRealShell (hw.continuous.norm.pow 2)).comp_measurable continuous_scatterShellPoint.measurable)
  have hIntW : (∫ x, W x ∂ν) =
      ∫ p : ℝ × sphere (0 : Position) 1, W (p.1 • (p.2 : Position)) ∂μr.prod positionSphereProbability :=
    integral_map continuous_scatterShellPoint.measurable.aemeasurable hw.continuous.measurable.aestronglyMeasurable
  have hE : (∫ x in ball (0 : Position) R, scatteringComplexPositionEnergyDensity V W x) =
      ∫ x, K x + Q x * ‖W x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    simp only [scatteringComplexPositionEnergyDensity, W, fderiv_add_const, K, Q]
    ring
  rw [← hIntW, hE] at hScat
  exact scatteringSliceEnergy_ge_after_wave_and_average_replacement hε ha hPos hK hQ
    (hWeighted (hψc.norm.pow 2)) (hWeighted (hw.continuous.norm.pow 2)) hNear hAvg hScat

/-- The torus slice estimate with separate errors for the potential replacement
and the shell average replacement. -/
theorem sharpScatteringTorusSliceLower (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (v : BoundedRepulsion)
    (H F ψ : Configuration (localTorusSliceBox L n) → ℂ) (M₁ M₂ : Fin n → ℝ)
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a l q ε : ℝ}
    (hl : l ≤ L.val / 2) (ha : 0 ≤ a) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hMass : (∫ x in ball (0 : Position) l, v.value x / 2) ≤ q)
    (hH : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      H (projectConfiguration (localTorusSliceBox L n) Z)))
    (hF : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      F (projectConfiguration (localTorusSliceBox L n) Z)))
    (hψ : Continuous (fun x : Torus L ↦ ψ (i.insertNth x Y)))
    (hSplit : ∀ X, H X + F X = ψ X)
    (hGrad : ∀ j ∈ isolatedTorusScatteringPartners L Finset.univ Y l,
      ∀ x ∈ closedBall (0 : Position) v.range,
        ‖fderiv ℝ (torusScatteringSlice L i Y (Y j) F) x‖ ≤ M₁ j)
    (hM₂ : ∀ j ∈ isolatedTorusScatteringPartners L Finset.univ Y l, 0 ≤ M₂ j)
    (hHess : ∀ j ∈ isolatedTorusScatteringPartners L Finset.univ Y l,
      ∀ x ∈ closedBall (0 : Position) l,
        ‖fderiv ℝ (fderiv ℝ (torusScatteringSlice L i Y (Y j) F)) x‖ ≤ M₂ j)
    (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ l ∧ HasNormalizedScatteringProfile v.radialValue a r)
    (hCenter : (∫ x : Position, x ∂scatteringShellLaw μr) = 0)
    (hK : Integrable (fun x : Torus L ↦ rescaledKineticCoefficient * ∑ d,
      ‖scatteringCartesianDerivative (localTorusSliceBox L n) i d H (i.insertNth x Y)‖ ^ 2)) :
    let b := localTorusSliceBox L n
    let J := isolatedTorusScatteringPartners L Finset.univ Y l
    (1 - ε) ^ 2 * a * (∑ j ∈ J,
      ‖∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr‖ ^ 2) -
      ((1 - ε) / ε) * (q * v.range ^ 2 * (∑ j ∈ J, (M₁ j) ^ 2) +
        (1 - ε) * a * l ^ 4 * (∑ j ∈ J, (M₂ j) ^ 2)) ≤
      (1 - ε) * (∫ x : Torus L, rescaledKineticCoefficient * ∑ d,
        ‖scatteringCartesianDerivative b i d H (i.insertNth x Y)‖ ^ 2) +
      ∑ j : Fin n, ∫ x : Torus L, v.periodize L (x - Y j) / 2 * ‖ψ (i.insertNth x Y)‖ ^ 2 := by
  let J := isolatedTorusScatteringPartners L (Finset.univ : Finset (Fin n)) Y l
  let K (j : Fin n) := localScatteringKineticDensity (torusScatteringSlice L i Y (Y j) H)
  let Q (j : Fin n) (x : Position) :=
    v.value x / 2 * ‖torusScatteringSlice L i Y (Y j) ψ x‖ ^ 2
  have hε₀ : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  obtain ⟨C, hC⟩ := v.bounded
  have hBound (r : ℝ) : ‖v.radialValue r‖ ≤ C := by
    unfold BoundedRepulsion.radialValue
    rw [Real.norm_of_nonneg (v.nonnegative _)]
    exact hC _
  have hOne (j : Fin n) (hj : j ∈ J) :
      (1 - ε) ^ 2 * a * ‖∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr‖ ^ 2 -
        ((1 - ε) / ε) * (q * v.range ^ 2 * (M₁ j) ^ 2 +
          (1 - ε) * a * l ^ 4 * (M₂ j) ^ 2) ≤
        (1 - ε) * (∫ x in ball (0 : Position) l, K j x) + ∫ x in ball (0 : Position) l, Q j x := by
    have hHigh := contDiff_torusScatteringSlice L i Y (Y j) H hH
    have hLow := contDiff_torusScatteringSlice L i Y (Y j) F hF
    have hFull (x : Position) : torusScatteringSlice L i Y (Y j) H x +
        torusScatteringSlice L i Y (Y j) F x = torusScatteringSlice L i Y (Y j) ψ x := hSplit _
    have hLocal := scatteringFrozenWave_slice_ge_averaged_of_ae_profile (V := v.radialValue)
      (H := torusScatteringSlice L i Y (Y j) H) (F := torusScatteringSlice L i Y (Y j) F)
      ha v.range_pos.le hε (fun _ ↦ v.nonnegative _) v.measurable_radialValue hBound
      (fun _ hr ↦ v.radialValue_eq_zero_of_range_lt hr) (hHigh.of_le (by simp))
      (hLow.of_le (by simp)) (hGrad j hj) (hM₂ j hj) (hHess j hj) hSupp hCenter
    dsimp only at hLocal
    simp only [hFull, v.radialValue_norm] at hLocal
    change _ ≤ ∫ x in ball (0 : Position) l, (1 - ε) * K j x + Q j x at hLocal
    have hKc : Continuous (K j) := continuous_const.mul
      (continuous_finsetSum _ (fun d _ ↦
        (((hHigh.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)))
    have hψc : Continuous (torusScatteringSlice L i Y (Y j) ψ) := by
      rw [← funext hFull]
      exact hHigh.continuous.add hLow.continuous
    have hKj := (hKc.continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall (0 : Position) l)).mono_set ball_subset_closedBall
    have hQj : IntegrableOn (Q j) (ball (0 : Position) l) := by
      refine (integrableOn_bounded_mul_of_isCompact (μ := volume)
        (isCompact_closedBall (0 : Position) l) (v.measurable.div_const 2)
        (C := C / 2) (fun x ↦ ?_) (hψc.norm.pow 2)).mono_set ball_subset_closedBall
      rw [Real.norm_of_nonneg (div_nonneg (v.nonnegative x) (by norm_num))]
      exact div_le_div_of_nonneg_right (hC x) (by norm_num)
    rw [integral_add (hKj.const_mul (1 - ε)) hQj, integral_const_mul] at hLocal
    refine le_trans ?_ hLocal
    apply sub_le_sub_left
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq (by ring))) (div_nonneg hε₀ hε.1.le)
    calc
      (M₁ j * v.range) ^ 2 * (∫ x in ball (0 : Position) l, v.value x / 2) ≤
          (M₁ j * v.range) ^ 2 * q := mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
      _ = _ := by ring
  have hSum := Finset.sum_le_sum hOne
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  refine hSum.trans ?_
  have hψ₂ : Integrable (fun x : Torus L ↦ ‖ψ (i.insertNth x Y)‖ ^ 2) :=
    (hψ.norm.pow 2).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_scatteringTorusSlice_ball_kinetic_le L i Y Finset.univ hl H hH hK) hε₀)
    (sum_scatteringTorusSlice_ball_potential_le L Finset.univ Y hl v _ hψ.measurable hψ₂)

/-- Inserting the distinguished particle in a fixed bath is continuous. -/
theorem continuous_insertNth_torus (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin n → Torus L) :
    Continuous (fun x : Torus L ↦ (i.insertNth x Y : Configuration (localTorusSliceBox L n))) := by
  apply continuous_pi
  intro j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simp only [Fin.insertNth_apply_same]
    exact continuous_id
  · simp only [Fin.insertNth_apply_succAbove]
    exact continuous_const

/-- The sharp scattering lower bound on one physical torus slice of a
finite Fourier polynomial. The kinetic energy uses the high modes, and
both the shell average and the directed potential use the full polynomial. -/
theorem sharpScatteringTorusSliceLower_fourier (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (P : ℝ)
    (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
    (v : BoundedRepulsion) (M₁ M₂ : Fin n → ℝ)
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a l q ε : ℝ}
    (hl : l ≤ L.val / 2) (ha : 0 ≤ a) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hMass : (∫ x in ball (0 : Position) l, v.value x / 2) ≤ q)
    (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ l ∧ HasNormalizedScatteringProfile v.radialValue a r)
    (hCenter : (∫ x : Position, x ∂scatteringShellLaw μr) = 0) :
    let b := localTorusSliceBox L n
    let H := filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i
    let F := filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i
    let ψ := configurationFourierPolynomial b S c
    let J := isolatedTorusScatteringPartners L Finset.univ Y l
    (∀ j ∈ J, ∀ x ∈ closedBall (0 : Position) v.range,
      ‖fderiv ℝ (torusScatteringSlice L i Y (Y j) F) x‖ ≤ M₁ j) →
    (∀ j ∈ J, 0 ≤ M₂ j) →
    (∀ j ∈ J, ∀ x ∈ closedBall (0 : Position) l,
      ‖fderiv ℝ (fderiv ℝ (torusScatteringSlice L i Y (Y j) F)) x‖ ≤ M₂ j) →
    (1 - ε) ^ 2 * a * (∑ j ∈ J,
      ‖∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr‖ ^ 2) -
      ((1 - ε) / ε) * (q * v.range ^ 2 * (∑ j ∈ J, (M₁ j) ^ 2) +
        (1 - ε) * a * l ^ 4 * (∑ j ∈ J, (M₂ j) ^ 2)) ≤
      (1 - ε) * (∫ x : Torus L, rescaledKineticCoefficient * ∑ d,
        ‖scatteringCartesianDerivative b i d H (i.insertNth x Y)‖ ^ 2) +
      ∑ j : Fin n, ∫ x : Torus L, v.periodize L (x - Y j) / 2 * ‖ψ (i.insertNth x Y)‖ ^ 2 := by
  dsimp only
  intro hGrad hM₂ hHess
  let b := localTorusSliceBox L n
  let hIns := continuous_insertNth_torus L i Y
  refine sharpScatteringTorusSliceLower L i Y v _ _ _ M₁ M₂ hl ha hε hMass
    (contDiff_configurationFourierPolynomial_lift b S _) (contDiff_configurationFourierPolynomial_lift b S _)
    ((continuous_configurationFourierPolynomial b S c).comp hIns) ?_ hGrad hM₂ hHess hSupp hCenter ?_
  · intro X
    simpa only [not_lt, filteredPositionFourierPolynomial] using
      (configurationFourierPolynomial_filter_add b S c (fun k ↦ P < momentumNorm L k) i X).symm
  · have hKc : Continuous (fun x : Torus L ↦ rescaledKineticCoefficient * ∑ d,
        ‖scatteringCartesianDerivative b i d
          (filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i)
          (i.insertNth x Y)‖ ^ 2) := by
      simp_rw [filteredPositionFourierPolynomial, scatteringCartesianDerivative_polynomial]
      exact continuous_const.mul (continuous_finsetSum _ (fun d _ ↦
        (((continuous_configurationFourierPolynomial b S _).comp hIns).norm.pow 2)))
    exact hKc.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

private def scatteringNormMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Position → E) (l : ℝ) (x : Position) : ℝ :=
  ‖G x‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 1 G x‖ ^ 2 + l ^ 4 * ‖iteratedFDeriv ℝ 2 G x‖ ^ 2

private theorem scatteringNormMoment_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Position → E) (l : ℝ) (x : Position) : 0 ≤ scatteringNormMoment G l x := by
  unfold scatteringNormMoment
  positivity

private theorem continuous_scatteringNormMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Position → E} (hG : ContDiff ℝ ∞ G) (l : ℝ) : Continuous (scatteringNormMoment G l) :=
  ((hG.continuous.norm.pow 2).add
    (continuous_const.mul ((hG.continuous_iteratedFDeriv (by simp)).norm.pow 2))).add
    (continuous_const.mul ((hG.continuous_iteratedFDeriv (by simp)).norm.pow 2))

private theorem scatteringNormMoment_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1) {G : Position → E} (hG : ContDiff ℝ ∞ G)
    {a l : ℝ} (ha : 0 ≤ a) (hal : a ≤ l) (x : Position) :
    scatteringNormMoment (L ∘ G) a x ≤ scatteringNormMoment G l x := by
  have hDer (n : ℕ) : ‖iteratedFDeriv ℝ n (L ∘ G) x‖ ≤ ‖iteratedFDeriv ℝ n G x‖ :=
    (L.norm_iteratedFDeriv_comp_left hG.contDiffAt (by simp)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)
  have h₀ := hDer 0
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h₀
  exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
    (mul_le_mul (pow_le_pow_left₀ ha hal 2) (pow_le_pow_left₀ (norm_nonneg _) (hDer 1) 2)
      (sq_nonneg _) (sq_nonneg _)))
    (mul_le_mul (pow_le_pow_left₀ ha hal 4) (pow_le_pow_left₀ (norm_nonneg _) (hDer 2) 2)
      (sq_nonneg _) (pow_nonneg (ha.trans hal) _))

private def scatteringBasis (i : Fin 3) : Position := EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem scatteringBasis_norm (i : Fin 3) : ‖scatteringBasis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i

private theorem scattering_opNorm_sq_le_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Position →L[ℝ] E) : ‖T‖ ^ 2 ≤ 3 * ∑ i : Fin 3, ‖T (scatteringBasis i)‖ ^ 2 := by
  let R (i : Fin 3) := ‖T (scatteringBasis i)‖
  have hNorm : ‖T‖ ≤ ∑ i, R i := by
    apply T.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    intro v
    have hv : (∑ i, v i • scatteringBasis i) = v := by
      simpa only [scatteringBasis, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    calc
      ‖T v‖ = ‖∑ i, v i • T (scatteringBasis i)‖ := by
        conv_lhs => rw [← hv]
        simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖v i • T (scatteringBasis i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, R i * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hSq : (∑ i, R i) ^ 2 ≤ 3 * ∑ i, R i ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg (R 0 - R 1), sq_nonneg (R 0 - R 2), sq_nonneg (R 1 - R 2)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hSq

private def scatteringEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) : (Position →L[ℝ] E) →L[ℝ] E :=
  ContinuousLinearMap.apply ℝ E (scatteringBasis i)

private theorem norm_scatteringEval_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (T : Position →L[ℝ] E) : ‖scatteringEval i T‖ ≤ ‖T‖ := by
  change ‖T (scatteringBasis i)‖ ≤ ‖T‖
  simpa only [scatteringBasis_norm, mul_one] using T.le_opNorm (scatteringBasis i)

private theorem scatteringNormMoment_fderiv {F : Position → ℂ} (l : ℝ) :
    scatteringNormMoment (fderiv ℝ F) l = localScatteringDerivativeMoment F 1 l := by
  ext x
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := F) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h
  simp only [scatteringNormMoment, localScatteringDerivativeMoment, norm_iteratedFDeriv_fderiv, h]

private theorem scatteringNormMoment_hessian {F : Position → ℂ} (l : ℝ) :
    scatteringNormMoment (fderiv ℝ (fderiv ℝ F)) l = localScatteringDerivativeMoment F 2 l := by
  ext x
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ F) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h
  simp only [scatteringNormMoment, localScatteringDerivativeMoment, norm_iteratedFDeriv_fderiv, h]

private theorem exists_centeredScattering_sobolev_of_components {α E : Type*}
    [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : α → E →L[ℝ] ℂ) (hL : ∀ i w, ‖L i w‖ ≤ ‖w‖) {A : ℝ} (hA : 0 ≤ A)
    (hNorm : ∀ w : E, ‖w‖ ^ 2 ≤ A * ∑ i, ‖L i w‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ}, 0 < l →
      ∀ (G : Position → E), ContDiff ℝ ∞ G →
      ∀ x ∈ closedBall (0 : Position) l, ‖G x‖ ^ 2 ≤
        C / l ^ 3 * ∫ z in closedBall (0 : Position) (2 * l), scatteringNormMoment G l z := by
  obtain ⟨C, hC, hSup⟩ := exists_local_sobolev_supremum_scaled
    (show Module.finrank ℝ Position = 3 by simp [Position])
  refine ⟨8 * (A * (Fintype.card α : ℝ) * C), by positivity, ?_⟩
  intro l hl G hG x hx
  let a := l / 2
  let I := ∫ z in closedBall (0 : Position) (2 * l), scatteringNormMoment G l z
  have ha : 0 < a := half_pos hl
  have hx' : x ∈ closedBall (0 : Position) (2 * a) := by
    simpa only [a, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using hx
  have hComponent (i : α) : ‖L i (G x)‖ ^ 2 ≤ C / a ^ 3 * I := by
    let f := L i ∘ G
    let B := closedBall (0 : Position) (3 * a)
    have hf : ContDiff ℝ ∞ f := (L i).contDiff.comp hG
    have hNormL : ‖L i‖ ≤ 1 := (L i).opNorm_le_bound zero_le_one
      (fun w ↦ by simpa only [one_mul] using hL i w)
    have hInt {R : ℝ} : IntegrableOn (scatteringNormMoment G l) (closedBall (0 : Position) R) :=
      (continuous_scatteringNormMoment hG l).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hMono : (∫ z in B, scatteringNormMoment f a z) ≤
        ∫ z in B, scatteringNormMoment G l z :=
      integral_mono_ae ((continuous_scatteringNormMoment hf a).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)) hInt
        (Eventually.of_forall (scatteringNormMoment_comp_le (L i) hNormL hG ha.le (half_le_self hl.le)))
    have hSub : B ⊆ closedBall (0 : Position) (2 * l) :=
      closedBall_subset_closedBall (by dsimp only [a]; linarith only [hl.le])
    have hLe : (∫ z in B, scatteringNormMoment f a z) ≤ I := hMono.trans
      (setIntegral_mono_set hInt (Eventually.of_forall (scatteringNormMoment_nonneg G l))
        (Eventually.of_forall fun _ hz ↦ hSub hz))
    exact (hSup 0 a ha f hf x hx').trans
      (mul_le_mul_of_nonneg_left hLe (div_nonneg hC (pow_nonneg ha.le _)))
  calc
    _ ≤ A * ∑ i, ‖L i (G x)‖ ^ 2 := hNorm _
    _ ≤ A * ∑ _ : α, C / a ^ 3 * I :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hComponent i) hA
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a, I]
      field_simp [hl.ne']
      ring

set_option maxHeartbeats 3000000 in
/-- The first and second derivatives on a centered ball are bounded by
their scaled moments on the doubled ball. -/
theorem exists_centeredScattering_derivative_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ}, 0 < l → ∀ (F : Position → ℂ), ContDiff ℝ ∞ F →
      ∀ x ∈ closedBall (0 : Position) l,
        (‖fderiv ℝ F x‖ ^ 2 ≤
          C / l ^ 3 * ∫ z in closedBall (0 : Position) (2 * l), localScatteringDerivativeMoment F 1 l z) ∧
        (‖fderiv ℝ (fderiv ℝ F) x‖ ^ 2 ≤
          C / l ^ 3 * ∫ z in closedBall (0 : Position) (2 * l), localScatteringDerivativeMoment F 2 l z) := by
  let L (i : Fin 3 × Fin 3) : (Position →L[ℝ] (Position →L[ℝ] ℂ)) →L[ℝ] ℂ :=
    (scatteringEval i.2).comp (scatteringEval i.1)
  have hL (i : Fin 3 × Fin 3) (T : Position →L[ℝ] (Position →L[ℝ] ℂ)) : ‖L i T‖ ≤ ‖T‖ :=
    (norm_scatteringEval_le i.2 (scatteringEval i.1 T)).trans (norm_scatteringEval_le i.1 T)
  have hLsum (T : Position →L[ℝ] (Position →L[ℝ] ℂ)) : ‖T‖ ^ 2 ≤ 9 * ∑ i, ‖L i T‖ ^ 2 := by
    calc
      _ ≤ 3 * ∑ i : Fin 3, ‖T (scatteringBasis i)‖ ^ 2 := scattering_opNorm_sq_le_sum T
      _ ≤ 3 * ∑ i : Fin 3, 3 * ∑ j : Fin 3, ‖(T (scatteringBasis i)) (scatteringBasis j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ scattering_opNorm_sq_le_sum (T _)) (by norm_num)
      _ = _ := by
        simp only [Fintype.sum_prod_type, ← Finset.mul_sum, L, scatteringEval,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        ring
  obtain ⟨C₁, hC₁, hGrad⟩ := exists_centeredScattering_sobolev_of_components
    (scatteringEval (E := ℂ)) norm_scatteringEval_le (show 0 ≤ (3 : ℝ) by norm_num) scattering_opNorm_sq_le_sum
  obtain ⟨C₂, hC₂, hHess⟩ := exists_centeredScattering_sobolev_of_components
    (α := Fin 3 × Fin 3) (E := Position →L[ℝ] (Position →L[ℝ] ℂ))
    L hL (A := 9) (by norm_num) (fun T ↦ by exact hLsum T)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro l hl F hF x hx
  have hGradSmooth : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hHessSmooth : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F)) := hGradSmooth.fderiv_right (by simp)
  have h₁ := hGrad hl _ hGradSmooth x hx
  have h₂ := hHess hl _ hHessSmooth x hx
  rw [scatteringNormMoment_fderiv] at h₁
  rw [scatteringNormMoment_hessian] at h₂
  have hPos (m : ℕ) : 0 ≤
      ∫ z in closedBall (0 : Position) (2 * l), localScatteringDerivativeMoment F m l z := by
    apply integral_nonneg
    intro z
    unfold localScatteringDerivativeMoment
    positivity
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₂) (by positivity)) (hPos _)),
    h₂.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₁) (by positivity)) (hPos _))⟩

set_option maxHeartbeats 1200000 in
/-- The torus slice estimate with derivative errors expressed as integrals
of the low-mode derivatives through order four. -/
theorem exists_sharpScatteringTorusSliceLower_fourier_momentBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {n : ℕ}
      (i : Fin (n + 1)) (Y : Fin n → Torus L) (P : ℝ)
      (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
      (v : BoundedRepulsion) {μr : Measure ℝ} [IsProbabilityMeasure μr] {a l q ε : ℝ},
      0 < l → 3 * l ≤ L.val / 2 → v.range ≤ l → 0 ≤ a → ε ∈ Ioo (0 : ℝ) 1 →
      (∫ x in ball (0 : Position) l, v.value x / 2) ≤ q →
      (∀ᵐ r ∂μr, a < r ∧ r ≤ l ∧ HasNormalizedScatteringProfile v.radialValue a r) →
      (∫ x : Position, x ∂scatteringShellLaw μr) = 0 →
      let b := localTorusSliceBox L n
      let H := filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i
      let F := filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i
      let ψ := configurationFourierPolynomial b S c
      let J := isolatedTorusScatteringPartners L Finset.univ Y l
      let E (m : ℕ) := (27 * C / l ^ 3) * ∫ x : Torus L,
        torusScatteringDerivativeMoment b i m l F (i.insertNth x Y)
      (1 - ε) ^ 2 * a * (∑ j ∈ J,
        ‖∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr‖ ^ 2) -
        ((1 - ε) / ε) * (q * v.range ^ 2 * E 1 + (1 - ε) * a * l ^ 4 * E 2) ≤
        (1 - ε) * (∫ x : Torus L, rescaledKineticCoefficient * ∑ d,
          ‖scatteringCartesianDerivative b i d H (i.insertNth x Y)‖ ^ 2) +
        ∑ j : Fin n, ∫ x : Torus L, v.periodize L (x - Y j) / 2 * ‖ψ (i.insertNth x Y)‖ ^ 2 := by
  obtain ⟨C, hC, hSob⟩ := exists_centeredScattering_derivative_bounds
  refine ⟨C, hC, ?_⟩
  intro L n i Y P S c v μr hProb a l q ε hl hSmall hRange ha hε hMass hSupp hCenter
  let b := localTorusSliceBox L n
  let F := filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i
  let J := isolatedTorusScatteringPartners L Finset.univ Y l
  let G (j : Fin n) := torusScatteringSlice L i Y (Y j) F
  let I (m : ℕ) (j : Fin n) :=
    ∫ x in closedBall (0 : Position) (2 * l), localScatteringDerivativeMoment (G j) m l x
  let M (m : ℕ) (j : Fin n) := Real.sqrt (C / l ^ 3 * I m j)
  have hFlift : ContDiff ℝ ∞ (fun Z : LiftedConfiguration b ↦ F (projectConfiguration b Z)) :=
    contDiff_configurationFourierPolynomial_lift b S _
  have hSmooth (j : Fin n) : ContDiff ℝ ∞ (G j) :=
    contDiff_torusScatteringSlice L i Y (Y j) F hFlift
  have hCoeff : 0 ≤ C / l ^ 3 := div_nonneg hC (pow_nonneg hl.le _)
  have hI (m : ℕ) (j : Fin n) : 0 ≤ I m j := by
    apply integral_nonneg
    intro x
    unfold localScatteringDerivativeMoment
    positivity
  have hMsq (m : ℕ) (j : Fin n) : (M m j) ^ 2 = C / l ^ 3 * I m j :=
    Real.sq_sqrt (mul_nonneg hCoeff (hI m j))
  have hMgrad (j : Fin n) (x : Position) (hx : x ∈ closedBall (0 : Position) v.range) :
      ‖fderiv ℝ (G j) x‖ ≤ M 1 j := by
    have hM₀ : 0 ≤ M 1 j := Real.sqrt_nonneg _
    refine (sq_le_sq₀ (norm_nonneg (fderiv ℝ (G j) x)) hM₀).mp ?_
    rw [hMsq]
    exact (hSob hl (G j) (hSmooth j) x (closedBall_subset_closedBall hRange hx)).1
  have hMhess (j : Fin n) (x : Position) (hx : x ∈ closedBall (0 : Position) l) :
      ‖fderiv ℝ (fderiv ℝ (G j)) x‖ ≤ M 2 j := by
    have hM₀ : 0 ≤ M 2 j := Real.sqrt_nonneg _
    refine (sq_le_sq₀ (norm_nonneg (fderiv ℝ (fderiv ℝ (G j)) x)) hM₀).mp ?_
    rw [hMsq]
    exact (hSob hl (G j) (hSmooth j) x hx).2
  have hMsum (m : ℕ) : (∑ j ∈ J, (M m j) ^ 2) ≤
      (27 * C / l ^ 3) * ∫ x : Torus L, torusScatteringDerivativeMoment b i m l F (i.insertNth x Y) := by
    have hMoment := sum_torusScatteringSlice_derivativeMoment_le L i Y Finset.univ hl hSmall m F hFlift
      (continuous_torusScatteringDerivativeMoment_polynomial b i m l S _)
    have hScale : C / l ^ 3 * 27 = 27 * C / l ^ 3 := by ring
    simpa only [hMsq, ← Finset.mul_sum, ← mul_assoc, hScale] using
      mul_le_mul_of_nonneg_left hMoment hCoeff
  have hSide : l ≤ L.val / 2 := le_trans (by linarith only [hl.le]) hSmall
  have hSharp := sharpScatteringTorusSliceLower_fourier L i Y P S c v (M 1) (M 2) hSide ha hε
    hMass hSupp hCenter (fun j _ ↦ hMgrad j) (fun _ _ ↦ Real.sqrt_nonneg _) (fun j _ ↦ hMhess j)
  have hε₀ : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  have hq : 0 ≤ q :=
    (integral_nonneg fun x ↦ div_nonneg (v.nonnegative x) (by norm_num)).trans hMass
  refine le_trans ?_ hSharp
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hMsum 1) (mul_nonneg hq (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (hMsum 2) (mul_nonneg (mul_nonneg hε₀ ha) (by positivity))))
    (div_nonneg hε₀ hε.1.le)

end
end BoseEinstein

