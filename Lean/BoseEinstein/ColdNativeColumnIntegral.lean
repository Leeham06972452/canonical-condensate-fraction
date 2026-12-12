import BoseEinstein.ColdNativePositiveCutEnergy
import BoseEinstein.ColdCutPreparationMatrix

/-! # Square-integrable coefficient-space columns of the physical cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

open private norm_sq_sum_smul_orthonormal from BoseEinstein.ColdCutPreparationMatrix

noncomputable section

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Countable I]

/-- A square-summable family of physical waves has a joint, strongly
measurable coefficient-space column. Its squared norm integrates to the
sum of the squared wave norms. -/
theorem exists_coldCutCoefficientColumn (w : I → Lp ℂ 2 μ) (hw : Summable (fun i ↦ ‖w i‖ ^ 2)) :
    ∃ φ : X → lp (fun _ : I ↦ ℂ) 2,
      AEStronglyMeasurable φ μ ∧
      (∀ᵐ x ∂μ, ∀ i, φ x i = conj (w i x)) ∧
      Integrable (fun x ↦ ‖φ x‖ ^ 2) μ ∧
      (∫ x, ‖φ x‖ ^ 2 ∂μ) = ∑' i, ‖w i‖ ^ 2 := by
  classical
  let A (x : X) (i : I) := conj (w i x)
  let N (x : X) := ∑' i : I, ENNReal.ofReal (‖w i x‖ ^ 2)
  have hN : Measurable N := Measurable.tsum (fun i ↦ ((Lp.stronglyMeasurable (w i)).measurable.norm.pow_const 2).ennreal_ofReal)
  have hInt : (∫⁻ x, N x ∂μ) = ENNReal.ofReal (∑' i, ‖w i‖ ^ 2) := by
    rw [show (fun x ↦ N x) = fun x ↦ ∑' i, ENNReal.ofReal (‖w i x‖ ^ 2) from rfl,
      lintegral_tsum (fun i ↦ ((Lp.stronglyMeasurable (w i)).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hw]
    exact tsum_congr fun i ↦ lintegral_ofReal_sq_norm_Lp (w i)
  have hFin : ∀ᵐ x ∂μ, N x < ∞ := ae_lt_top hN (hInt ▸ ENNReal.ofReal_ne_top)
  have hMem : ∀ᵐ x ∂μ, Memℓp (A x) 2 := by
    filter_upwards [hFin] with x hx
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    have h := ENNReal.hasSum_toReal hx.ne
    simpa only [A, ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_conj,
      ENNReal.toReal_ofReal (sq_nonneg _)] using h.summable
  let φ (x : X) : lp (fun _ : I ↦ ℂ) 2 := if h : Memℓp (A x) 2 then ⟨A x, h⟩ else 0
  have hPoint : ∀ᵐ x ∂μ, ∀ i, φ x i = A x i := by
    filter_upwards [hMem] with x hx
    intro i
    have hφx : φ x = ⟨A x, hx⟩ := dite_eq_left hx
    rw [hφx]
  have hφ : AEStronglyMeasurable φ μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
      (f := fun F x ↦ ∑ i ∈ F, lp.single 2 i (A x i)) ?_ ?_
    · intro F
      have hF := Finset.aestronglyMeasurable_sum (f := fun i x ↦ lp.single 2 i (A x i)) F (fun i _ ↦
        (lp.isometry_single (p := 2) (E := fun _ : I ↦ ℂ) i).continuous.comp_aestronglyMeasurable
          (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (w i))))
      convert hF using 1
      funext x
      rw [Finset.sum_apply]
    · filter_upwards [hPoint] with x hx
      have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (φ x)
      change Tendsto (fun F : Finset I ↦ ∑ i ∈ F, lp.single 2 i (φ x i)) atTop (𝓝 (φ x)) at h
      simpa only [hx] using h
  have hNorm : ∀ᵐ x ∂μ, ENNReal.ofReal (‖φ x‖ ^ 2) = N x := by
    filter_upwards [hPoint] with x hx
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (φ x)
    simp only [hx, A, Complex.norm_conj, ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable]
  have hInt' := (lintegral_congr_ae hNorm).trans hInt
  have hNormI : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ :=
    ⟨(hφ.norm.pow 2), by
      unfold HasFiniteIntegral
      simpa only [Real.enorm_of_nonneg (sq_nonneg _)] using
        (hInt'.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨φ, hφ, hPoint, hNormI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hNormI (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hInt'
  have h := congrArg ENNReal.toReal hInt'
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] using h

omit [Countable I] in
set_option maxHeartbeats 1500000 in
/-- Testing the coefficient column by any vector gives the actual
square-summable wave synthesis almost everywhere. -/
theorem scatteringTrialSynthesis_ae_inner_coldCutColumn
    (w : I → Lp ℂ 2 μ) (hw : Summable (fun i ↦ ‖w i‖ ^ 2))
    (φ : X → lp (fun _ : I ↦ ℂ) 2) (hφ : AEStronglyMeasurable φ μ)
    (hMem : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    (hCoord : ∀ᵐ x ∂μ, ∀ i, φ x i = conj (w i x)) (y : lp (fun _ : I ↦ ℂ) 2) :
    (scatteringTrialSynthesis w hw y : X → ℂ) =ᵐ[μ] fun x ↦ ⟪φ x, y⟫_ℂ := by
  classical
  let H := lp (fun _ : I ↦ ℂ) 2
  let A := scatteringTrialSynthesis w hw
  let M := ∫ x, ‖φ x‖ ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hPt (z : H) (x : X) : ‖⟪φ x, z⟫_ℂ‖ ^ 2 ≤ ‖φ x‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
  have hFun (z : H) : MemLp (fun x ↦ ⟪φ x, z⟫_ℂ) 2 μ := by
    have hz : AEStronglyMeasurable (fun x ↦ ⟪φ x, z⟫_ℂ) μ := hφ.inner aestronglyMeasurable_const
    apply (memLp_two_iff_integrable_sq_norm hz).mpr
    refine (hMem.mul_const (‖z‖ ^ 2)).mono' (hz.norm.pow 2) ?_
    exact Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hPt z x
  let Q (z : H) := (hFun z).toLp (fun x ↦ ⟪φ x, z⟫_ℂ)
  have hQ (z : H) : Q z =ᵐ[μ] fun x ↦ ⟪φ x, z⟫_ℂ := (hFun z).coeFn_toLp
  let L : H →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := Q
      map_add' := fun z z' ↦ by
        apply Lp.ext
        filter_upwards [hQ (z + z'), hQ z, hQ z', Lp.coeFn_add (Q z) (Q z')] with x h0 h1 h2 h3
        simp only [h0, h3, Pi.add_apply, h1, h2, inner_add_right]
      map_smul' := fun a z ↦ by
        apply Lp.ext
        filter_upwards [hQ (a • z), hQ z, Lp.coeFn_smul a (Q z)] with x h0 h1 h2
        simp only [h0, h2, Pi.smul_apply, h1, inner_smul_right, smul_eq_mul, RingHom.id_apply] }
  have hBound (z : H) : ‖L z‖ ≤ Real.sqrt M * ‖z‖ := by
    change ‖Q z‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [OAI.IndicatorStrong.norm_sq_integral, mul_pow, Real.sq_sqrt hM, ← integral_mul_const]
    refine integral_mono_ae ((Lp.memLp (Q z)).integrable_norm_pow (by norm_num)) (hMem.mul_const _) ?_
    filter_upwards [hQ z] with x hx
    rw [hx]
    exact hPt z x
  let B := L.mkContinuous (Real.sqrt M) hBound
  have hSingle (i : I) : B (lp.single 2 i (1 : ℂ)) = A (lp.single 2 i (1 : ℂ)) := by
    rw [show A (lp.single 2 i (1 : ℂ)) = w i from scatteringTrialSynthesis_single w hw i]
    change Q (lp.single 2 i (1 : ℂ)) = w i
    apply Lp.ext
    filter_upwards [hQ (lp.single 2 i (1 : ℂ)), hCoord] with x hx hxi
    rw [hx, ← inner_conj_symm (𝕜 := ℂ) (φ x) (lp.single 2 i (1 : ℂ)), lp.inner_single_left]
    simp [RCLike.inner_apply, hxi]
  have hSame (i : I) : B (lp.single 2 i (y i)) = A (lp.single 2 i (y i)) := by
    have hScale : lp.single (E := fun _ : I ↦ ℂ) 2 i (y i) = (y i) • lp.single 2 i (1 : ℂ) := by
      simpa only [smul_eq_mul, mul_one] using lp.single_smul (E := fun _ : I ↦ ℂ) 2 i (y i) (1 : ℂ)
    rw [hScale, map_smul, map_smul, hSingle]
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y
  have hEq : B y = A y := (h.mapL B).unique ((h.mapL A).congr_fun hSame)
  change (A y : X → ℂ) =ᵐ[μ] _
  rw [← hEq]
  exact hQ y

omit [Countable I] in
set_option maxHeartbeats 1800000 in
/-- A coefficient column with a spectral resolution has the expected
operator trace against every bounded operator. The Gram eigenvalue
identity and the wave synthesis determine each trace summand. -/
theorem coldCutColumn_integral_inner_eq_gramTrace {J : Type*} [Countable J]
    (w : I → Lp ℂ 2 μ) (hw : Summable (fun i ↦ ‖w i‖ ^ 2))
    (φ : X → lp (fun _ : I ↦ ℂ) 2) (hφ : AEStronglyMeasurable φ μ)
    (hMem : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    (hCoord : ∀ᵐ x ∂μ, ∀ i, φ x i = conj (w i x))
    (e : J → lp (fun _ : I ↦ ℂ) 2) (he : Orthonormal ℂ e)
    (weight : J → ℝ)
    (hEig : ∀ j, scatteringTrialGram (scatteringTrialSynthesis w hw) (e j) = (weight j : ℂ) • e j)
    (hExpansion : ∀ᵐ x ∂μ, HasSum (fun i ↦ ⟪e i, φ x⟫_ℂ • e i) (φ x))
    (V : lp (fun _ : I ↦ ℂ) 2 →L[ℂ] lp (fun _ : I ↦ ℂ) 2) :
    Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) μ ∧
      (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) = ∑' i, weight i * (⟪e i, V (e i)⟫_ℂ).re := by
  let H := lp (fun _ : I ↦ ℂ) 2
  let A := scatteringTrialSynthesis w hw
  let F (i : J) (x : X) := ⟪e i, φ x⟫_ℂ * ⟪φ x, V (e i)⟫_ℂ
  have hV (z : H) (x : X) : ‖⟪φ x, V z⟫_ℂ‖ ≤ ‖φ x‖ * (‖V‖ * ‖z‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (V.le_opNorm z) (norm_nonneg _))
  have hF (i : J) : AEStronglyMeasurable (F i) μ :=
    (aestronglyMeasurable_const.inner hφ).mul (hφ.inner aestronglyMeasurable_const)
  have hI (i : J) : Integrable (F i) μ := by
    refine (hMem.const_mul ‖V‖).mono' (hF i) (Eventually.of_forall fun x ↦ ?_)
    simp only [F, norm_mul]
    calc
      _ ≤ (‖e i‖ * ‖φ x‖) * (‖φ x‖ * (‖V‖ * ‖e i‖)) :=
        mul_le_mul (norm_inner_le_norm _ _) (hV _ _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [he.norm_eq_one i]; ring
  have hMain : Integrable (fun x ↦ ⟪φ x, V (φ x)⟫_ℂ) μ := by
    refine (hMem.const_mul ‖V‖).mono' (hφ.inner (V.continuous.comp_aestronglyMeasurable hφ))
      (Eventually.of_forall fun x ↦ (hV (φ x) x).trans_eq (by ring))
  have hPart (s : Finset J) (x : X) : ‖∑ i ∈ s, F i x‖ ≤ ‖V‖ * ‖φ x‖ ^ 2 := by
    let z : H := ∑ i ∈ s, ⟪e i, φ x⟫_ℂ • e i
    have hZ : ‖z‖ ≤ ‖φ x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [show ‖z‖ ^ 2 = _ from norm_sq_sum_smul_orthonormal e he s (fun i ↦ ⟪e i, φ x⟫_ℂ)]
      simpa only [Complex.normSq_eq_norm_sq] using he.sum_inner_products_le (s := s) (φ x)
    have hEq : (∑ i ∈ s, F i x) = ⟪φ x, V z⟫_ℂ := by
      rw [show z = _ from rfl, map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [F, map_smul, inner_smul_right]
    rw [hEq]
    exact ((hV z x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)) (norm_nonneg _))).trans_eq (by ring)
  have hPoint : ∀ᵐ x ∂μ, HasSum (fun i ↦ F i x) ⟪φ x, V (φ x)⟫_ℂ := by
    filter_upwards [hExpansion] with x hx
    have h := hx.mapL ((innerSL ℂ (φ x)).comp V)
    refine h.congr_fun (fun i ↦ ?_)
    change F i x = ⟪φ x, V (⟪e i, φ x⟫_ℂ • e i)⟫_ℂ
    simp only [F, map_smul, inner_smul_right]
  have hMeas (s : Finset J) : AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, F i x) μ := by
    have h := Finset.aestronglyMeasurable_sum s (fun i _ ↦ hF i)
    convert h using 1
    funext x
    rw [Finset.sum_apply]
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun s : Finset J ↦ ∑ i ∈ s, F i x) atTop (𝓝 ⟪φ x, V (φ x)⟫_ℂ) := hPoint
  have hDCT := tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖V‖ * ‖φ x‖ ^ 2)
    (Eventually.of_forall hMeas) (Eventually.of_forall fun s ↦ Eventually.of_forall (hPart s))
    (hMem.const_mul ‖V‖) hLim
  have hSum : HasSum (fun i ↦ ∫ x, F i x ∂μ) (∫ x, ⟪φ x, V (φ x)⟫_ℂ ∂μ) := by
    have hStep (s : Finset J) : (∫ x, ∑ i ∈ s, F i x ∂μ) = ∑ i ∈ s, ∫ x, F i x ∂μ :=
      integral_finsetSum _ (fun i _ ↦ hI i)
    change Tendsto (fun s : Finset J ↦ ∑ i ∈ s, ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, ⟪φ x, V (φ x)⟫_ℂ ∂μ))
    simpa only [hStep] using hDCT
  have hTerm (i : J) : (∫ x, F i x ∂μ) = (weight i : ℂ) * ⟪e i, V (e i)⟫_ℂ := by
    have hAE (z : H) : (A z : X → ℂ) =ᵐ[μ] fun x ↦ ⟪φ x, z⟫_ℂ :=
      scatteringTrialSynthesis_ae_inner_coldCutColumn w hw φ hφ hMem hCoord z
    calc
      _ = ⟪A (e i), A (V (e i))⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hAE (e i), hAE (V (e i))] with x h₁ h₂
        simp only [F, RCLike.inner_apply, h₁, h₂, ← inner_conj_symm (𝕜 := ℂ) (e i) (φ x)]
        ring
      _ = _ := by
        rw [← A.adjoint_inner_left, ← ContinuousLinearMap.comp_apply]
        change ⟪scatteringTrialGram A (e i), V (e i)⟫_ℂ = _
        rw [hEig, inner_smul_left, Complex.conj_ofReal]
  refine ⟨Complex.reCLM.integrable_comp hMain, ?_⟩
  have hRe := hSum.mapL Complex.reCLM
  rw [← Complex.reCLM.integral_comp_comm hMain] at hRe
  have h : HasSum (fun i ↦ weight i * (⟪e i, V (e i)⟫_ℂ).re) (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) := by
    simpa only [hTerm, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hRe
  exact h.tsum_eq.symm

omit [Countable I] in
set_option maxHeartbeats 1650000 in
/-- When the Gram spectrum accounts for the full column trace, the
column lies almost everywhere in the occupied spectral subspace. -/
theorem coldCutColumn_ae_expansion_of_gramMass {J : Type*} [Countable J]
    (w : I → Lp ℂ 2 μ) (hw : Summable (fun i ↦ ‖w i‖ ^ 2))
    (φ : X → lp (fun _ : I ↦ ℂ) 2) (hφ : AEStronglyMeasurable φ μ)
    (hMem : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    (hCoord : ∀ᵐ x ∂μ, ∀ i, φ x i = conj (w i x))
    (M : Submodule ℂ (lp (fun _ : I ↦ ℂ) 2)) [M.HasOrthogonalProjection] [Mᗮ.HasOrthogonalProjection]
    (B : HilbertBasis J ℂ M) (weight : J → ℝ) (hWeight : ∀ j, 0 ≤ weight j)
    (hEig : ∀ j, scatteringTrialGram (scatteringTrialSynthesis w hw) (B j : lp (fun _ : I ↦ ℂ) 2) =
      (weight j : ℂ) • (B j : lp (fun _ : I ↦ ℂ) 2))
    (hTrace : HasSum weight (∫ x, ‖φ x‖ ^ 2 ∂μ)) :
    ∀ᵐ x ∂μ, HasSum (fun j ↦ ⟪(B j : lp (fun _ : I ↦ ℂ) 2), φ x⟫_ℂ •
      (B j : lp (fun _ : I ↦ ℂ) 2)) (φ x) := by
  let H := lp (fun _ : I ↦ ℂ) 2
  let A := scatteringTrialSynthesis w hw
  let P (x : X) := M.orthogonalProjectionOnto (φ x)
  let Q (x : X) := Mᗮ.orthogonalProjectionOnto (φ x)
  let E (j : J) : H := B j
  have hPythag (x : X) : ‖φ x‖ ^ 2 = ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 := Submodule.norm_sq_eq_add_norm_sq_projection (φ x) M
  have hP : Integrable (fun x ↦ ‖P x‖ ^ 2) μ := by
    refine hMem.mono' ((M.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable hφ).norm.pow 2) ?_
    exact Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
      (le_add_of_nonneg_right (sq_nonneg ‖Q x‖)).trans_eq (hPythag x).symm
  have hQ : Integrable (fun x ↦ ‖Q x‖ ^ 2) μ := by
    refine hMem.mono' ((Mᗮ.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable hφ).norm.pow 2) ?_
    exact Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
      (le_add_of_nonneg_left (sq_nonneg ‖P x‖)).trans_eq (hPythag x).symm
  have hCoeff (x : X) (j : J) : ⟪B j, P x⟫_ℂ = ⟪E j, φ x⟫_ℂ :=
    M.inner_orthogonalProjectionOnto_eq_of_mem_left (B j) (φ x)
  have hSquare (j : J) : ‖A (E j)‖ ^ 2 = weight j := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← A.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
    change (⟪E j, (scatteringTrialGram A) (E j)⟫_ℂ).re = _
    rw [hEig, inner_smul_right, inner_self_eq_norm_sq_to_K, show ‖E j‖ = 1 from B.orthonormal.norm_eq_one j]
    simp
  have hRead (j : J) : (∫⁻ x, ENNReal.ofReal (‖⟪E j, φ x⟫_ℂ‖ ^ 2) ∂μ) = ENNReal.ofReal (weight j) := by
    have hAE := scatteringTrialSynthesis_ae_inner_coldCutColumn w hw φ hφ hMem hCoord (E j)
    calc
      _ = ∫⁻ x, ENNReal.ofReal (‖A (E j) x‖ ^ 2) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hAE] with x hx
        rw [hx, norm_inner_symm]
      _ = _ := (lintegral_ofReal_sq_norm_Lp _).trans (congrArg ENNReal.ofReal (hSquare j))
  have hPoint (x : X) : ENNReal.ofReal (‖P x‖ ^ 2) = ∑' j, ENNReal.ofReal (‖⟪E j, φ x⟫_ℂ‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (P x))
    simp only [HilbertBasis.repr_apply_apply, hCoeff, ENNReal.toReal_ofNat, Real.rpow_two,
      LinearIsometryEquiv.norm_map] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable, h.tsum_eq]
  have hIntegral : (∫ x, ‖P x‖ ^ 2 ∂μ) = ∫ x, ‖φ x‖ ^ 2 ∂μ := by
    have hEq : ENNReal.ofReal (∫ x, ‖P x‖ ^ 2 ∂μ) = ENNReal.ofReal (∫ x, ‖φ x‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hP (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      simp only [hPoint]
      have hMeas (j : J) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖⟪E j, φ x⟫_ℂ‖ ^ 2)) μ :=
        ((aestronglyMeasurable_const.inner hφ).norm.pow 2).aemeasurable.ennreal_ofReal
      rw [lintegral_tsum hMeas]
      simp only [hRead, ← ENNReal.ofReal_tsum_of_nonneg hWeight hTrace.summable, hTrace.tsum_eq]
    have h := congrArg ENNReal.toReal hEq
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] using h
  have hZero : (∫ x, ‖Q x‖ ^ 2 ∂μ) = 0 := by
    have h := integral_congr_ae (Eventually.of_forall (f := ae μ) hPythag)
    rw [integral_add hP hQ, hIntegral] at h
    linarith only [h]
  have hAE := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hQ).mp hZero
  filter_upwards [hAE] with x hx
  have hxQ : Q x = 0 := by
    apply norm_eq_zero.mp
    by_contra h
    exact (pow_ne_zero 2 h) hx
  have hxP : (P x : H) = φ x := by
    have h := M.starProjection_add_starProjection_orthogonal (φ x)
    change (P x : H) + (Q x : H) = φ x at h
    simpa only [hxQ, Submodule.coe_zero, add_zero] using h
  have h := (B.hasSum_repr (P x)).mapL M.subtypeL
  simpa only [map_smul, Submodule.subtypeL_apply, HilbertBasis.repr_apply_apply, hCoeff, hxP] using h

end
end BoseEinstein
