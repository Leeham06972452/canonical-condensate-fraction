import BoseEinstein.ColdNativeBoundedNegativeCut
import BoseEinstein.StaticProbeBoundedAttractiveVariational
import BoseEinstein.CanonicalColdJointShortagePressure

/-! The bounded-repulsion cold cutoff Gibbs bound and its repulsive pressure consequence. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped ENNReal Classical InnerProductSpace ComplexConjugate

open private scatteringTrialSectorWaveSynthesis scatteringTrialSectorWaveSynthesis_compact
  scatteringTrialSectorSynthesis from BoseEinstein.ScatteringTrialDensityMatrixSector
open private coldCut_gram_coordinates_hasSum coldCut_referenceMean_le coldCutMultiplier_opNorm_le_one
  from BoseEinstein.ColdCutProbeTiltState

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section NegativeCut

variable (b : Box) (v : BoundedRepulsion) (T : Temperature) {η : Torus b.side → ℝ}
  (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
  (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
  (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t)

set_option maxHeartbeats 3100000 in
/-- The countable normalized Gram spectrum controls its mean unperturbed
energy by the entropy of the physical cutoff state. The cutoff is a
contraction for every nonnegative tilt parameter. -/
theorem coldBoundedNegativeCutGibbsBaseline_sub_temperature_entropy_le
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T) :
    coldBoundedNegativeCutGibbsBaseline b v T hm hη hrange hK₀ hK ht -
        T.val * (coldBoundedNegativeCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ).entropy ≤
      -T.val * Real.log (scatteringTrialSectorMass (coldBoundedNegativeCutGibbsColumn b v T hm hη hrange hK₀ hK ht)) := by
  classical
  let u := coldBoundedNegativeCutGibbsColumn b v T hm hη hrange hK₀ hK ht
  let hu := summable_coldBoundedNegativeCutGibbsColumn_norm_sq b v T hm hη hrange hK₀ hK ht
  let J := formEmbedding b (.bounded v)
  let A := scatteringTrialSectorWaveSynthesis u hu
  let hA := scatteringTrialSectorWaveSynthesis_compact u hu
  let B := scatteringTrialGramBasis A hA
  let s := coldBoundedNegativeCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ
  let R := scatteringTrialSectorMass u
  let E := boundedEigenenergy b v
  let W := boltzmannWeight E T
  let eigenvalue (j : s.Index) := scatteringTrialEigenvalue (A := A) j
  let c := cutFieldMultiplier b (fun x ↦ η x ^ 2) (-t)
  let M := boundedRealMultiplication c (coldCutMultiplier_memLp b hm ht)
  let e (i : BoundedEigenIndex b v) := (boundedEigenbasis b v i).val
  let m (j : s.Index) (i : BoundedEigenIndex b v) := ‖(B j : lp (fun _ ↦ ℂ) 2) i‖ ^ 2
  let q (i : BoundedEigenIndex b v) := ‖J (u i)‖ ^ 2 / R
  have hR : 0 < R := coldBoundedNegativeCutGibbsColumn_mass_pos b v T hm hη hrange hK₀ hK ht hZ
  have hEigen (j : s.Index) : 0 < eigenvalue j := scatteringTrialEigenvalue_pos A hA j
  have hOrtho : Orthonormal ℂ e := (boundedEigenbasis b v).orthonormal
  have hM : ‖M‖ ≤ 1 := coldCutMultiplier_opNorm_le_one b hm ht
  have hMd (x y : ConfigurationL2 b) : ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_boundedRealMultiplication c _) x y
  have hRows (j : s.Index) : HasSum (m j) 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (B j : lp (fun _ : BoundedEigenIndex b v ↦ ℂ) 2)
    have hn : ‖(B j : lp (fun _ : BoundedEigenIndex b v ↦ ℂ) 2)‖ = 1 :=
      B.orthonormal.norm_eq_one j
    simpa only [m, ENNReal.toReal_ofNat, Real.rpow_two, hn, one_pow] using h
  have hMix (i : BoundedEigenIndex b v) : HasSum (fun j ↦ s.weight j * m j i) (q i) := by
    let x : lp (fun _ : BoundedEigenIndex b v ↦ ℂ) 2 := lp.single 2 i 1
    have h := (coldCut_gram_coordinates_hasSum A hA x).div_const R
    have hWave : A x = J (u i) := by
      change J (scatteringTrialSynthesis u hu (lp.single 2 i 1)) = _
      rw [scatteringTrialSynthesis_single]
    rw [hWave] at h
    refine h.congr_fun (fun j ↦ ?_)
    let g := (B j : lp (fun _ : BoundedEigenIndex b v ↦ ℂ) 2)
    have hi : ‖⟪g, x⟫_ℂ‖ = ‖g i‖ := by
      rw [norm_inner_symm (𝕜 := ℂ) g x]
      change ‖⟪lp.single 2 i (1 : ℂ), g⟫_ℂ‖ = _
      rw [lp.inner_single_left]
      simp [RCLike.inner_apply]
    change eigenvalue j / R * m j i = eigenvalue j * ‖⟪g, x⟫_ℂ‖ ^ 2 / R
    rw [hi]
    exact div_mul_eq_mul_div _ _ _
  have hLocal (j : s.Index) : ∃ E', HasSum (fun i ↦ E i * m j i) E' ∧ E' ≤ -T.val * Real.log (eigenvalue j) := by
    let φ := J (s.state j)
    let g := (B j : lp (fun _ : BoundedEigenIndex b v ↦ ℂ) 2)
    have hNorm : ‖φ.val‖ = 1 := s.orthonormal_state.norm_eq_one j
    have hAdj : A.adjoint φ = (Real.sqrt (eigenvalue j) : ℂ) • g := by
      change A.adjoint (J ((Real.sqrt (eigenvalue j) : ℂ)⁻¹ • (scatteringTrialSectorSynthesis u hu) g)) = _
      rw [map_smul, map_smul]
      change (Real.sqrt (eigenvalue j) : ℂ)⁻¹ • scatteringTrialGram A g = _
      have hg : scatteringTrialGram A g = (eigenvalue j : ℂ) • g := scatteringTrialGram_eigen A hA j
      rw [hg, smul_smul]
      congr 1
      have hs : (Real.sqrt (eigenvalue j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hEigen j)).ne'
      field_simp [hs]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hEigen j).le]
    have hPoint (i : BoundedEigenIndex b v) :
        m j i * (eigenvalue j / W i) = ‖⟪e i, M φ.val⟫_ℂ‖ ^ 2 := by
      have hLeft : A.adjoint φ i = (Real.sqrt (W i) : ℂ) * ⟪e i, M φ.val⟫_ℂ := by
        change (J.comp (scatteringTrialSynthesis u hu)).adjoint φ i = _
        rw [scatteringTrialSynthesis_comp_adjoint_apply]
        change ⟪(J (u i)).val, φ.val⟫_ℂ = _
        rw [coldBoundedNegativeCutGibbsColumn_wave, inner_smul_left, Complex.conj_ofReal, hMd]
      have hc := congrArg (fun x : lp (fun _ : BoundedEigenIndex b v ↦ ℂ) 2 ↦ ‖x i‖ ^ 2) hAdj
      change ‖A.adjoint φ i‖ ^ 2 = ‖((Real.sqrt (eigenvalue j) : ℂ) • g) i‖ ^ 2 at hc
      rw [hLeft, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hc
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hEigen j).le] at hc
      rw [Real.sq_sqrt (show 0 ≤ W i from (boltzmannWeight_pos E T i).le)] at hc
      rw [← mul_div_assoc]
      apply (div_eq_iff (show W i ≠ 0 from (boltzmannWeight_pos E T i).ne')).mpr
      calc
        m j i * eigenvalue j = eigenvalue j * m j i := mul_comm _ _
        _ = W i * ‖⟪e i, M φ.val⟫_ℂ‖ ^ 2 := hc.symm
        _ = _ := mul_comm _ _
    have hs := (hOrtho.inner_products_summable (M φ.val)).hasSum
    have hb := hOrtho.tsum_inner_products_le (M φ.val)
    have hb' := (M.le_opNorm φ.val).trans (mul_le_of_le_one_left (norm_nonneg _) hM)
    rw [hNorm] at hb'
    exact coldCut_referenceMean_le T E (m j) (boundedEigenenergy_nonneg b v)
      (fun _ ↦ sq_nonneg _) (hRows j) (hEigen j)
      (hb.trans (pow_le_one₀ (norm_nonneg _) hb')) (hs.congr_fun hPoint)
  have hLog (j : s.Index) : Real.log (eigenvalue j) = Real.log (s.weight j) + Real.log R := by
    change Real.log (eigenvalue j) = Real.log (eigenvalue j / R) + Real.log R
    rw [Real.log_div (hEigen j).ne' hR.ne']
    ring
  have hTerm (j : s.Index) : s.weight j * (-T.val * Real.log (eigenvalue j)) =
      T.val * Real.negMulLog (s.weight j) - (T.val * Real.log R) * s.weight j := by
    rw [hLog, Real.negMulLog]
    ring
  have hEntropy := (s.canonicalFreeEnergy_le T).2.1
  have hEnergy : HasSum (fun j ↦ s.weight j * (-T.val * Real.log (eigenvalue j)))
      (T.val * s.entropy - T.val * Real.log R) := by
    have h := (hEntropy.hasSum.mul_left T.val).sub (s.weight_sum.mul_left (T.val * Real.log R))
    rw [mul_one] at h
    exact h.congr_fun hTerm
  have hBound := (expectation_le_of_measurement_matrix s.weight q m E (fun j ↦ -T.val * Real.log (eigenvalue j))
    s.weight_nonneg (fun i ↦ div_nonneg (sq_nonneg _) hR.le) (fun _ _ ↦ sq_nonneg _)
    (boundedEigenenergy_nonneg b v) hMix hLocal hEnergy.summable).2
  rw [hEnergy.tsum_eq] at hBound
  have hQ : (∑' i, q i * E i) = coldBoundedNegativeCutGibbsBaseline b v T hm hη hrange hK₀ hK ht := by
    unfold coldBoundedNegativeCutGibbsBaseline
    change (∑' i, q i * E i) = (∑' i, E i * ‖J (u i)‖ ^ 2) / R
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    unfold q
    ring
  rw [hQ] at hBound
  linarith only [hBound]

/-- Cold-regime tilting bound for the actual bounded-repulsion spectral state.
The logarithmic cost is the canonical cut normalization and the gradient
cost is controlled by the corresponding physical tilted occupation. -/
theorem coldBoundedNegativeCutGibbsTrial_excessFreeEnergy_le
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T) :
    let s := coldBoundedNegativeCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let μ := canonicalCutLaw b (.bounded v) T
    s.energy - T.val * s.entropy - canonicalFreeEnergy b (.bounded v) T ≤
      -T.val * Real.log (staticFieldPartitionRatio μ S (-t)) +
        (t ^ 2 * K) * staticFieldTiltedMean μ S (-t) := by
  intro s S μ
  let U := staticFieldPartitionRatio μ S (-t)
  have hMass := coldBoundedNegativeCutGibbsColumn_mass_eq b v T hm hη hrange hK₀ hK ht hZ
  have hPos := coldBoundedNegativeCutGibbsColumn_mass_pos b v T hm hη hrange hK₀ hK ht hZ
  rw [hMass] at hPos
  have hU : 0 < U := pos_of_mul_pos_right hPos hZ.le
  have hEntropy := coldBoundedNegativeCutGibbsBaseline_sub_temperature_entropy_le b v T hm hη hrange hK₀ hK ht hZ
  rw [hMass, Real.log_mul hZ.ne' hU.ne'] at hEntropy
  have hEnergy := coldBoundedNegativeCutGibbsTrial_energy_le b v T hm hη hrange hK₀ hK ht hZ
  change s.energy - T.val * s.entropy -
      (-T.val * Real.log (interactionPartitionFunction b (.bounded v) T)) ≤ _
  linarith only [hEntropy, hEnergy]


end NegativeCut

set_option maxHeartbeats 1500000 in
/-- A bounded repulsive probe satisfies the Gibbs variational inequality
with the quadratic energy and the actual cut occupation of the trial. -/
theorem SectorSpectralTrial.boundedRepulsivePressure_le_staticCutMoment {b : Box} {v : BoundedRepulsion}
    (s : SectorSpectralTrial b (.bounded v)) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C) :
    -canonicalStaticFieldPressure b (.bounded v) T w (-1) ≤
      s.energy - T.val * s.entropy - canonicalFreeEnergy b (.bounded v) T + s.staticCutMoment w := by
  let W (i : s.Index) := (formEmbedding b (.bounded v) (s.state i)).val
  let P (i : s.Index) := ∫ X, cutFieldSum b w X * ‖W i X‖ ^ 2
  have hS₀ (X : Configuration b) : 0 ≤ cutFieldSum b w X := Finset.sum_nonneg fun i _ ↦ hw₀ (X i)
  have hSC (X : Configuration b) : cutFieldSum b w X ≤ (b.particles : ℝ) * C :=
    (Finset.sum_le_sum fun i _ ↦ (le_abs_self (w (X i))).trans (hwC (X i))).trans_eq (by simp)
  have hP₀ (i : s.Index) : 0 ≤ P i := integral_nonneg fun X ↦ mul_nonneg (hS₀ X) (sq_nonneg _)
  have hPC (i : s.Index) : P i ≤ (b.particles : ℝ) * C := by
    have hInt : Integrable (fun X ↦ ‖W i X‖ ^ 2) := (Lp.memLp (W i)).integrable_norm_pow (by norm_num)
    have hNorm : ‖W i‖ = 1 := s.orthonormal_state.norm_eq_one i
    have h := integral_mono (integrable_weighted_norm_sq (cutFieldSum b w)
      (measurable_cutFieldSum b hw) hS₀ hSC (W i)) (hInt.const_mul ((b.particles : ℝ) * C))
      (fun X ↦ mul_le_mul_of_nonneg_right (hSC X) (sq_nonneg _))
    rw [integral_const_mul, ← OAI.IndicatorStrong.norm_sq_integral (W i), hNorm, one_pow, mul_one] at h
    exact h
  have hPS : Summable (fun i ↦ s.weight i * P i) := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (hP₀ i))
    (fun i ↦ mul_le_mul_of_nonneg_left (hPC i) (s.weight_nonneg i)) (s.weight_sum.summable.mul_right _)
  choose q hq hDeriv using fun i ↦ exists_hasDerivWithinAt_staticProbePathDiagonal_bounded_of_aeContinuousAt
    b v hw hCont hw₀ hwC (s.state i)
  have hQS : Summable (fun i ↦ s.weight i * q i) := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (hq i).1)
    (fun i ↦ mul_le_mul_of_nonneg_left (hq i).2 (s.weight_nonneg i)) s.energy_summable
  have hQLe : (∑' i, s.weight i * q i) ≤ s.energy :=
    hQS.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (hq i).2 (s.weight_nonneg i)) s.energy_summable
  have hE : HasSum (fun i ↦ s.weight i * (q i + P i))
      ((∑' i, s.weight i * q i) + s.staticCutMoment w) :=
    (hQS.hasSum.add hPS.hasSum).congr_fun (fun i ↦ mul_add _ _ _)
  have hPressure := canonicalStaticFieldPressure_le_sectorTrial_of_diagonals b (.bounded v) T
    (boundedPartitionFunction_pos b v T) hw hw₀ hwC s (fun i ↦ q i + P i) _ hE hDeriv
  linarith only [hPressure, hQLe]

set_option maxHeartbeats 1500000 in
/-- The active quarter-cell pressure forces a negative Laplace bound at
the bounded-repulsion time cut on the concentric half-cells. -/
theorem exists_canonicalBoundedColdTrimmedLaplace_of_staticPressure :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (v : BoundedRepulsion) (T : Temperature) {m : ℕ},
      0 < m → ∀ (S : Finset (Child m)) {ε γ : ℝ}, 0 < ε →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      γ * (S.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b (.bounded v) T
        (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / radius ^ 2)) →
      ∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∉ U, η x = 0) ∧
        (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.bounded v) T) ≤
          Real.exp (-(S.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3)) := by
  obtain ⟨C, hC, hCutoff⟩ := exists_canonicalColdTrimmedCutoff
  refine ⟨C, hC, ?_⟩
  intro b v T m hm S ε γ hε radius inner U hTemp hBarrier
  let V := Interaction.bounded v
  let field := ε / radius ^ 2
  let K := C / radius ^ 2
  let N := (S.card : ℝ)
  let density := (b.particles : ℝ) / b.side.val ^ 3
  let meanBound := density * (N * (radius / 2) ^ 3)
  let barrier := γ * N * radius
  have hZ : 0 < interactionPartitionFunction b V T := boundedPartitionFunction_pos b v T
  have hRadius : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hField : 0 < field := div_pos hε (sq_pos_of_pos hRadius)
  have hK : 0 ≤ K := div_nonneg hC.le (sq_nonneg _)
  obtain ⟨η, hCont, hSmooth, hη, hPlateau, hSupport, hGrad⟩ := hCutoff b.side hm S
  have hmη := hCont.measurable
  let w (x : Torus b.side) := field * η x ^ 2
  let s := coldBoundedNegativeCutGibbsTrial b v T hmη hSmooth hη hK hGrad zero_le_one hZ
  let Occup := cutFieldSum b (fun x ↦ η x ^ 2)
  let M := staticFieldTiltedMean (canonicalCutLaw b V T) Occup (-1)
  have hTemp' : T.val * meanBound ≤ barrier / 2 := by
    have h := mul_le_mul_of_nonneg_right hTemp (show 0 ≤ N * radius / 8 by positivity)
    change T.val * density * radius ^ 2 * (N * radius / 8) ≤ 4 * γ * (N * radius / 8) at h
    dsimp only [meanBound, barrier]
    linarith only [h, show T.val * (density * (N * (radius / 2) ^ 3)) =
      T.val * density * radius ^ 2 * (N * radius / 8) by ring, show γ * N * radius / 2 =
      4 * γ * (N * radius / 8) by ring]
  have hMean := integral_canonicalCutLaw_trimmedField_le b V T hZ hm S hmη hη hSupport
  have hBarrier' := coldProbe_repulsiveBarrier_le b V T hZ hmη
    (measurableSet_coldProbeHalfRegion _ _ _ _) hη hPlateau hField.le hBarrier
  have hw : Measurable w := (hmη.pow_const 2).const_mul field
  have hwCont : Continuous w := (hCont.pow 2).const_mul field
  have hw₀ (x : Torus b.side) : 0 ≤ w x := mul_nonneg hField.le (sq_nonneg _)
  have hwC (x : Torus b.side) : |w x| ≤ field := by
    rw [abs_of_nonneg (hw₀ x)]
    exact mul_le_of_le_one_right hField.le (pow_le_one₀ (hη x).1 (hη x).2)
  have hStatic := s.boundedRepulsivePressure_le_staticCutMoment T hw
    (Eventually.of_forall fun _ ↦ hwCont.continuousAt) hw₀ hwC
  have hOccupation : s.staticCutMoment (fun x ↦ η x ^ 2) = M :=
    (coldBoundedNegativeCutGibbsTrial_occupation_hasSum b v T hmη hSmooth hη hK hGrad zero_le_one hZ).tsum_eq
  change _ ≤ _ + s.staticCutMoment (fun x ↦ field * η x ^ 2) at hStatic
  rw [s.staticCutMoment_const_mul, hOccupation,
    canonicalStaticFieldPressure_repulsive_mul b V T (fun x ↦ η x ^ 2) field] at hStatic
  have hTilt := coldBoundedNegativeCutGibbsTrial_excessFreeEnergy_le b v T hmη hSmooth hη hK hGrad zero_le_one hZ
  simp only [one_pow, one_mul] at hTilt
  have hLaplace := canonicalColdCut_laplace_le b V T hZ hmη hη (add_pos_of_pos_of_nonneg hField hK)
    hTemp' hMean hBarrier' hStatic hTilt
  refine ⟨η, hmη, hη, hSupport, ?_⟩
  have hScale : barrier / (2 * (field + K)) = N * (γ / (2 * (ε + C)) * radius ^ 3) := by
    dsimp only [barrier, field, K]
    field_simp [hRadius.ne', (add_pos hε hC).ne']
  simpa only [staticFieldPartitionRatio, neg_mul, one_mul, hScale] using hLaplace

end
end BoseEinstein
