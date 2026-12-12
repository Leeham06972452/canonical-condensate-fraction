import BoseEinstein.CanonicalTerminalRectangleTransport
import BoseEinstein.DeletionTransportEndpointSampler

/-! # The common accepted law at the two terminal sites -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]

/-- The common endpoint intensity, weighted by the route acceptance
probability in the same measured environment. -/
def deletionCommonAcceptedEnvironment (ν : Measure E) (e δ : ℝ) (a b accept : E → ℝ) :
    Measure E :=
  ν.withDensity (fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (b y) * accept y))

theorem isFiniteMeasure_deletionIntensity (ν : Measure E) {a : E → ℝ}
    (ha : Integrable a ν) (h₀ : ∀ᵐ y ∂ν, 0 ≤ a y) :
    IsFiniteMeasure (ν.withDensity (fun y ↦ ENNReal.ofReal (a y))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ha h₀]
  exact ENNReal.ofReal_lt_top

private theorem commonDeletionWeight_le_pair {e δ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    commonDeletionWeight e δ a b ≤ a ∧ commonDeletionWeight e δ a b ≤ b := by
  unfold commonDeletionWeight
  split
  · exact ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  · exact ⟨ha, hb⟩

/-- The accepted marginal is dominated by either original endpoint
marginal and by the target intensity times the environment probability. -/
theorem deletionCommonAcceptedEnvironment_le (ν : Measure E) {e δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) {a b accept : E → ℝ}
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hb₀ : ∀ᵐ y ∂ν, 0 ≤ b y)
    (hAccept : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1) :
    deletionCommonAcceptedEnvironment ν e δ a b accept ≤ ν.withDensity (fun y ↦ ENNReal.ofReal (a y)) ∧
    deletionCommonAcceptedEnvironment ν e δ a b accept ≤ ν.withDensity (fun y ↦ ENNReal.ofReal (b y)) ∧
    deletionCommonAcceptedEnvironment ν e δ a b accept ≤ ENNReal.ofReal e • ν := by
  have hLe : ∀ᵐ y ∂ν, commonDeletionWeight e δ (a y) (b y) * accept y ≤ a y ∧
      commonDeletionWeight e δ (a y) (b y) * accept y ≤ b y ∧
      commonDeletionWeight e δ (a y) (b y) * accept y ≤ e := by
    filter_upwards [ha₀, hb₀, hAccept] with y ha hb hAc
    have hWeight := commonDeletionWeight_mem_Icc hδ₀ hδ (a y) (b y)
    have hLeWeight := mul_le_of_le_one_right hWeight.1 hAc.2
    have hPair := commonDeletionWeight_le_pair (e := e) (δ := δ) ha hb
    exact ⟨hLeWeight.trans hPair.1, hLeWeight.trans hPair.2, hLeWeight.trans hWeight.2⟩
  refine ⟨withDensity_mono (hLe.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.1),
    withDensity_mono (hLe.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.2.1), ?_⟩
  rw [← withDensity_const]
  exact withDensity_mono (hLe.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.2.2)

theorem isFiniteMeasure_deletionCommonAcceptedEnvironment (ν : Measure E) [IsFiniteMeasure ν]
    {a b accept : E → ℝ} {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hb₀ : ∀ᵐ y ∂ν, 0 ≤ b y)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1) :
    IsFiniteMeasure (deletionCommonAcceptedEnvironment ν e δ a b accept) := by
  refine ⟨lt_of_le_of_lt (Measure.le_iff.mp
    (deletionCommonAcceptedEnvironment_le ν hδ₀ hδ ha₀ hb₀ hProb).2.2 univ MeasurableSet.univ) ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem deletion_comp_mono (κ : Kernel E Y) {ν μ : Measure E} (h : ν ≤ μ) :
    κ ∘ₘ ν ≤ κ ∘ₘ μ := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
  exact lintegral_mono' h le_rfl

/-- Projecting the common accepted environment gives submeasures of both
unrestricted endpoint deletion laws. Their mass is identical and its
lower bound uses only the two deviations and the average rejection. -/
theorem deletionCommonAcceptedLaw_mass (ν : Measure E) [IsProbabilityMeasure ν]
    (K₁ K₂ : Kernel E Y) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {a b accept : E → ℝ} {e δ errA errB reject : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (ha : Measurable a) (hb : Measurable b)
    (haI : Integrable a ν) (hbI : Integrable b ν) (hAccept : Measurable accept)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hb₀ : ∀ᵐ y ∂ν, 0 ≤ b y)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1)
    (hErrA : (∫ y, |a y - e| ∂ν) ≤ errA) (hErrB : (∫ y, |b y - e| ∂ν) ≤ errB)
    (hReject : (∫ y, 1 - accept y ∂ν) ≤ reject) :
    let νacc := deletionCommonAcceptedEnvironment ν e δ a b accept
    let A := K₁ ∘ₘ νacc
    let B := K₂ ∘ₘ νacc
    A ≤ K₁ ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (a y)) ∧
    B ≤ K₂ ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (b y)) ∧
    A univ = B univ ∧
    e - 2 * (errA + errB) - e * reject ≤ A.real univ := by
  intro νacc A B
  have hDom := deletionCommonAcceptedEnvironment_le ν hδ₀ hδ ha₀ hb₀ hProb
  have hMass₁ : A univ = νacc univ := by
    change (K₁ ∘ₘ νacc) univ = _
    rw [Measure.bind_apply MeasurableSet.univ K₁.aemeasurable]
    simp
  have hMass₂ : B univ = νacc univ := by
    change (K₂ ∘ₘ νacc) univ = _
    rw [Measure.bind_apply MeasurableSet.univ K₂.aemeasurable]
    simp
  refine ⟨deletion_comp_mono K₁ hDom.1, deletion_comp_mono K₂ hDom.2.1, hMass₁.trans hMass₂.symm, ?_⟩
  let w (y : E) := commonDeletionWeight e δ (a y) (b y) * accept y
  have hwMeas : Measurable w := (measurable_commonDeletionWeight ha hb).mul hAccept
  have hBounds : ∀ᵐ y ∂ν, w y ∈ Icc (0 : ℝ) e := by
    filter_upwards [hProb] with y hy
    have hw := commonDeletionWeight_mem_Icc hδ₀ hδ (a y) (b y)
    exact ⟨mul_nonneg hw.1 hy.1, (mul_le_of_le_one_right hw.1 hy.2).trans hw.2⟩
  have hw : Integrable w ν := (integrable_const e).mono' hwMeas.aestronglyMeasurable <|
    hBounds.mono fun _ hy ↦ (Real.norm_of_nonneg hy.1).symm ▸ hy.2
  have hReal : A.real univ = ∫ y, w y ∂ν := by
    rw [measureReal_def, hMass₁]
    change ((ν.withDensity fun y ↦ ENNReal.ofReal (w y)) univ).toReal = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw (hBounds.mono fun _ h ↦ h.1),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hBounds.mono fun _ h ↦ h.1))]
  rw [hReal]
  exact terminalAcceptedDeletionMass_ge_of_supply hδ₀ hδ ha hb haI hbI hAccept hProb hErrA hErrB hReject

/-- Averaging conditional comparisons on the accepted environments
costs at most the target intensity times the unweighted mean error. -/
theorem deletionCommonAcceptedLaw_totalVariation_le (ν : Measure E) [IsFiniteMeasure ν]
    (K₁ K₂ : Kernel E Y) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {a b accept : E → ℝ} {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    (ha : Measurable a) (hb : Measurable b) (hAccept : Measurable accept)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hb₀ : ∀ᵐ y ∂ν, 0 ≤ b y)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1)
    (ε : E → ℝ≥0∞)
    (hTV : ∀ᵐ y ∂ν, 0 < commonDeletionWeight e δ (a y) (b y) * accept y →
      ((K₁ y).toSignedMeasure - (K₂ y).toSignedMeasure).totalVariation univ ≤ ε y) :
    let νacc := deletionCommonAcceptedEnvironment ν e δ a b accept
    let _ := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hb₀ hProb
    ((K₁ ∘ₘ νacc).toSignedMeasure - (K₂ ∘ₘ νacc).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal e * ∫⁻ y, ε y ∂ν := by
  intro νacc hFinite
  have hLe : νacc ≤ ENNReal.ofReal e • ν :=
    (deletionCommonAcceptedEnvironment_le ν hδ₀ hδ ha₀ hb₀ hProb).2.2
  let w (y : E) := ENNReal.ofReal (commonDeletionWeight e δ (a y) (b y) * accept y)
  have hw : Measurable w := ((measurable_commonDeletionWeight ha hb).mul hAccept).ennreal_ofReal
  have hTVacc :
      ∀ᵐ y ∂νacc, ((K₁ y).toSignedMeasure - (K₂ y).toSignedMeasure).totalVariation univ ≤ ε y := by
    change ∀ᵐ y ∂ν.withDensity w, _
    rw [ae_withDensity_iff hw]
    exact hTV.mono fun _ h hPos ↦ h (ENNReal.ofReal_pos.mp (bot_lt_iff_ne_bot.mpr hPos))
  calc
    _ ≤ ∫⁻ y, ε y ∂νacc := deletionKernelMixture_totalVariation_le_lintegral νacc K₁ K₂ ε hTVacc
    _ ≤ ∫⁻ y, ε y ∂(ENNReal.ofReal e • ν) := lintegral_mono' hLe le_rfl
    _ = _ := lintegral_smul_measure _ _

end
end BoseEinstein
