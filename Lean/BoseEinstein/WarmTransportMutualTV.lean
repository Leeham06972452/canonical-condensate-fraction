import BoseEinstein.DeletionTransportCommonAcceptedLaw
import BoseEinstein.DeletionTransportAveragedProjection

/-! # Mutual total variation of the two warm deletion transports

The centered likelihood estimates in the transport proof use unnormalized
accepted draws. The kernels on the common accepted environment are normalized.
The acceptance factor in the conditional comparison cancels against the same
factor in the environment density before applying Cauchy–Schwarz.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]

/-- A weighted centered likelihood estimate survives averaging over the
common accepted environment. The bound uses the second moment with the
common intensity weight and its given probability reference measure. -/
theorem warmTransportAcceptedKernel_centeredTotalVariation_le
    (ν : Measure E) [IsProbabilityMeasure ν]
    (K L : Kernel E X) [IsFiniteKernel K] [IsFiniteKernel L]
    {M accept C : E → ℝ} {V : ℝ}
    (hM : Measurable M) (hAccept : Measurable accept) (hC : Measurable C)
    (hMBounds : ∀ᵐ y ∂ν, M y ∈ Icc (0 : ℝ) 1)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1)
    (hC₀ : ∀ᵐ y ∂ν, 0 ≤ C y)
    (hInt : Integrable (fun y ↦ M y * C y) ν)
    (hMoment : (∫ y, M y * C y ∂ν) ≤ V)
    (hErr : ∀ᵐ y ∂ν, ENNReal.ofReal (accept y) *
      ((K y).toSignedMeasure - (L y).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (Real.sqrt (C y)))
    [IsFiniteMeasure (ν.withDensity (fun y ↦ ENNReal.ofReal (M y * accept y)))] :
    let σ := ν.withDensity (fun y ↦ ENNReal.ofReal (M y * accept y))
    ((K ∘ₘ σ).toSignedMeasure - (L ∘ₘ σ).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (Real.sqrt V) := by
  intro σ
  let w (y : E) := ENNReal.ofReal (M y * accept y)
  let ε (y : E) := ENNReal.ofReal (Real.sqrt (C y) / accept y)
  let F (y : E) := Real.sqrt (M y * C y)
  have hw : Measurable w := (hM.mul hAccept).ennreal_ofReal
  have hεMeas : Measurable ε :=
    ((Real.continuous_sqrt.measurable.comp hC).div hAccept).ennreal_ofReal
  have hFMeas : Measurable F := Real.continuous_sqrt.measurable.comp (hM.mul hC)
  have hF₀ (y : E) : 0 ≤ F y := Real.sqrt_nonneg _
  have hF2 : (fun y ↦ (F y) ^ 2) =ᵐ[ν] fun y ↦ M y * C y := by
    filter_upwards [hMBounds, hC₀] with y hMy hCy
    exact Real.sq_sqrt (mul_nonneg hMy.1 hCy)
  have hFLp : MemLp F 2 ν :=
    (memLp_two_iff_integrable_sq hFMeas.aestronglyMeasurable).2 (hInt.congr hF2.symm)
  have hε : ∀ᵐ y ∂σ,
      ((K y).toSignedMeasure - (L y).toSignedMeasure).totalVariation univ ≤ ε y := by
    change ∀ᵐ y ∂ν.withDensity w, _
    rw [ae_withDensity_iff hw]
    filter_upwards [hMBounds, hErr] with y hMy hEy hwy
    have hPos : 0 < accept y := by
      have hPos : 0 < M y * accept y := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hwy)
      exact pos_of_mul_pos_right hPos hMy.1
    change _ ≤ ENNReal.ofReal (Real.sqrt (C y) / accept y)
    rw [ENNReal.ofReal_div_of_pos hPos]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hPos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    simpa only [mul_comm] using hEy
  calc
    _ ≤ ∫⁻ y, ε y ∂σ := deletionKernelMixture_totalVariation_le_lintegral σ K L ε hε
    _ = ∫⁻ y, w y * ε y ∂ν := lintegral_withDensity_eq_lintegral_mul ν hw hεMeas
    _ ≤ ∫⁻ y, ENNReal.ofReal (F y) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hMBounds, hProb, hC₀] with y hMy hPy hCy
      by_cases hPos : 0 < accept y
      · have hSqrtM : M y ≤ Real.sqrt (M y) := by
          have hSquare := mul_le_of_le_one_right hMy.1 hMy.2
          have hSqrt := Real.sqrt_le_sqrt hSquare
          rwa [← pow_two, Real.sqrt_sq hMy.1] at hSqrt
        have hBound : M y * Real.sqrt (C y) ≤ F y := by
          dsimp only [F]
          rw [Real.sqrt_mul hMy.1]
          exact mul_le_mul_of_nonneg_right hSqrtM (Real.sqrt_nonneg _)
        dsimp only [w, ε]
        rw [← ENNReal.ofReal_mul (mul_nonneg hMy.1 hPy.1), mul_assoc,
          mul_comm (accept y), div_mul_cancel₀ _ hPos.ne']
        exact ENNReal.ofReal_le_ofReal hBound
      · have hZero : accept y = 0 := le_antisymm (le_of_not_gt hPos) hPy.1
        simp [w, hZero]
    _ = ENNReal.ofReal (∫ y, F y ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal (hFLp.integrable (by norm_num))
        (Filter.Eventually.of_forall hF₀)).symm
    _ ≤ ENNReal.ofReal (Real.sqrt V) := by
      apply ENNReal.ofReal_le_ofReal
      have hCS := integral_abs_le_sqrt_secondMoment hFLp
      simp only [abs_of_nonneg (hF₀ _)] at hCS
      exact hCS.trans (Real.sqrt_le_sqrt ((integral_congr_ae hF2).trans_le hMoment))

/-- Combine the two centered changes with the comparison of the common
target laws. The middle cost is paid on the accepted mass only. -/
theorem warmTransportCommonAccepted_totalVariation_le_of_centeredMoments
    (ν : Measure E) [IsProbabilityMeasure ν]
    (K₁ K₂ T₁ T₂ : Kernel E X) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    [IsFiniteKernel T₁] [IsFiniteKernel T₂]
    {a b accept C₁ C₂ : E → ℝ} {e δ V₁ V₂ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (he : e ≤ 1)
    (ha : Measurable a) (hb : Measurable b) (hAccept : Measurable accept)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hb₀ : ∀ᵐ y ∂ν, 0 ≤ b y)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1)
    (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (hC₁₀ : ∀ᵐ y ∂ν, 0 ≤ C₁ y) (hC₂₀ : ∀ᵐ y ∂ν, 0 ≤ C₂ y)
    (hInt₁ : Integrable (fun y ↦ commonDeletionWeight e δ (a y) (b y) * C₁ y) ν)
    (hInt₂ : Integrable (fun y ↦ commonDeletionWeight e δ (a y) (b y) * C₂ y) ν)
    (hMoment₁ : (∫ y, commonDeletionWeight e δ (a y) (b y) * C₁ y ∂ν) ≤ V₁)
    (hMoment₂ : (∫ y, commonDeletionWeight e δ (a y) (b y) * C₂ y ∂ν) ≤ V₂)
    (hErr₁ : ∀ᵐ y ∂ν, ENNReal.ofReal (accept y) *
      ((K₁ y).toSignedMeasure - (T₁ y).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (Real.sqrt (C₁ y)))
    (hErr₂ : ∀ᵐ y ∂ν, ENNReal.ofReal (accept y) *
      ((T₂ y).toSignedMeasure - (K₂ y).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (Real.sqrt (C₂ y)))
    {routeError : ℝ≥0∞}
    (hRoute : ∀ᵐ y ∂ν, 0 < commonDeletionWeight e δ (a y) (b y) * accept y →
      ((T₁ y).toSignedMeasure - (T₂ y).toSignedMeasure).totalVariation univ ≤ routeError) :
    let σ := deletionCommonAcceptedEnvironment ν e δ a b accept
    let _ := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hb₀ hProb
    ((K₁ ∘ₘ σ).toSignedMeasure - (K₂ ∘ₘ σ).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (Real.sqrt V₁) + routeError * σ univ + ENNReal.ofReal (Real.sqrt V₂) := by
  intro σ hσ
  let M (y : E) := commonDeletionWeight e δ (a y) (b y)
  have hM : Measurable M := measurable_commonDeletionWeight ha hb
  have hBounds : ∀ᵐ y ∂ν, M y ∈ Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun y ↦
    let h := commonDeletionWeight_mem_Icc hδ₀ hδ (a y) (b y)
    ⟨h.1, h.2.trans he⟩
  let _ : IsFiniteMeasure (ν.withDensity (fun y ↦ ENNReal.ofReal (M y * accept y))) := hσ
  have hFirst := warmTransportAcceptedKernel_centeredTotalVariation_le ν K₁ T₁ hM hAccept
    hC₁ hBounds hProb hC₁₀ hInt₁ hMoment₁ hErr₁
  have hLast := warmTransportAcceptedKernel_centeredTotalVariation_le ν T₂ K₂ hM hAccept
    hC₂ hBounds hProb hC₂₀ hInt₂ hMoment₂ hErr₂
  have hRouteσ : ∀ᵐ y ∂σ,
      ((T₁ y).toSignedMeasure - (T₂ y).toSignedMeasure).totalVariation univ ≤ routeError := by
    let w (y : E) := ENNReal.ofReal (M y * accept y)
    have hw : Measurable w := (hM.mul hAccept).ennreal_ofReal
    change ∀ᵐ y ∂ν.withDensity w, _
    rw [ae_withDensity_iff hw]
    exact hRoute.mono fun _ h hPos ↦ h (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hPos))
  exact deletionTransport_totalVariation_le _ _ _ _ hFirst hLast
    (deletionKernelMixture_totalVariation_le σ T₁ T₂ hRouteσ)

end
end BoseEinstein
