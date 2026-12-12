import BoseEinstein.TerminalGaussianIntensity
import BoseEinstein.TerminalCoherentCountMixture
import BoseEinstein.LocalEquilibriumRadiusSaturation
import BoseEinstein.LocalEquilibriumTranslatedAmplitude
import Mathlib.Probability.Moments.Covariance

/-!
# Terminal-window counts of the displaced thermal field
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal NNReal Topology

noncomputable section

/-- The continuous thermal field plus an independent constant condensate
amplitude, evaluated in the terminal cube's Cartesian coordinates. -/
def terminalDisplacedField (q : ℂ × ContinuousMap Position ℂ) (x : Fin 3 → ℝ) : ℂ :=
  addConstantContinuousField q (WithLp.toLp 2 x)

theorem measurable_terminalDisplacedField :
    Measurable (fun q : (ℂ × ContinuousMap Position ℂ) × (Fin 3 → ℝ) ↦
      terminalDisplacedField q.1 q.2) := by
  change Measurable (fun q : (ℂ × ContinuousMap Position ℂ) × (Fin 3 → ℝ) ↦
    q.1.1 + q.1.2 (WithLp.toLp 2 q.2))
  have hToLp : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → Position) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)
  exact (by fun_prop : Continuous _).measurable

theorem integrable_terminalDisplacedField_on_compact {Q : Set (Fin 3 → ℝ)}
    (hQ : IsCompact Q) (q : ℂ × ContinuousMap Position ℂ) :
    Integrable (fun x ↦ ‖terminalDisplacedField q x‖ ^ 2)
      ((volume : Measure (Fin 3 → ℝ)).restrict Q) :=
  (((addConstantContinuousField q).continuous.comp
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ))).norm.pow 2).continuousOn.integrableOn_compact hQ

/-- The actual uniform circular phase has fixed squared radius. -/
theorem ae_norm_sq_condensatePhaseLaw (r : ℝ) :
    ∀ᵐ z ∂condensatePhaseLaw r, ‖z‖ ^ 2 = r ^ 2 := by
  have hMeas : Measurable (fun u : Circle ↦ (u : ℂ) * (r : ℂ)) :=
    Circle.measurable_coe.mul_const _
  have hSet : MeasurableSet {z : ℂ | ‖z‖ ^ 2 = r ^ 2} := by
    exact measurableSet_eq_fun (continuous_norm.pow 2).measurable measurable_const
  rw [condensatePhaseLaw, ae_map_iff hMeas.aemeasurable hSet]
  apply ae_of_all
  intro u
  simp [Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The evaluation laws of the centered circular Gaussian thermal field.
The mixed covariance is the covariance of the field at `x` with the
conjugated field at `y`. -/
def TerminalGaussianField (μ : Measure (ContinuousMap Position ℂ)) (b : ℝ≥0)
    (g : (Fin 3 → ℝ) → ℂ) : Prop :=
  ∀ x y, CircularGaussianPair μ (fun φ ↦ φ (WithLp.toLp 2 x))
    (fun φ ↦ φ (WithLp.toLp 2 y)) b (g (x - y))

theorem TerminalGaussianField.integral_eval_mul_conj
    {μ : Measure (ContinuousMap Position ℂ)} {b : ℝ≥0}
    {g : (Fin 3 → ℝ) → ℂ} (hG : TerminalGaussianField μ b g) (x y : Fin 3 → ℝ) :
    (∫ φ, φ (WithLp.toLp 2 x) * conj (φ (WithLp.toLp 2 y)) ∂μ) = g (x - y) :=
  ((hG x y).integral_mul_conj (ContinuousMap.measurable_eval _)
    (ContinuousMap.measurable_eval _)).2

theorem terminalGaussianField_zero :
    TerminalGaussianField (Measure.dirac (0 : ContinuousMap Position ℂ)) 0 (fun _ ↦ 0) := by
  intro x y u v
  let F (φ : ContinuousMap Position ℂ) := u * φ (WithLp.toLp 2 x) + v * φ (WithLp.toLp 2 y)
  have hF : Measurable F := (measurable_const.mul (ContinuousMap.measurable_eval _)).add
    (measurable_const.mul (ContinuousMap.measurable_eval _))
  refine ⟨0, by simp, ?_⟩
  change (Measure.dirac (0 : ContinuousMap Position ℂ)).map F = circularGaussian 0
  rw [Measure.map_dirac' hF, circularGaussian_zero]
  simp [F]

private theorem nonneg_integral_prod_of_constant_rows {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [SFinite ν] {F : A × B → ℝ}
    (hF : Measurable F) (h₀ : ∀ p, 0 ≤ F p) {c : ℝ}
    (hI : ∀ a, Integrable (fun b ↦ F (a, b)) ν)
    (hRow : ∀ᵐ a ∂μ, (∫ b, F (a, b) ∂ν) = c) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) = c := by
  have hRows : Integrable (fun a ↦ ∫ b, ‖F (a, b)‖ ∂ν) μ := by
    simp_rw [Real.norm_of_nonneg (h₀ _)]
    have hEq : (fun a ↦ ∫ b, F (a, b) ∂ν) =ᵐ[μ] fun _ ↦ c := hRow
    exact (integrable_const c).congr hEq.symm
  have hInt : Integrable F (μ.prod ν) := (integrable_prod_iff hF.aestronglyMeasurable).2
    ⟨ae_of_all _ hI, hRows⟩
  refine ⟨hInt, ?_⟩
  rw [integral_prod F hInt, integral_congr_ae hRow, integral_const, probReal_univ, one_smul]

/-- The total one-point intensity is the squared condensate radius plus
the diagonal thermal covariance. -/
theorem TerminalGaussianField.displaced_intensity_mean
    {μ : Measure (ContinuousMap Position ℂ)} [IsProbabilityMeasure μ] {b : ℝ≥0}
    {g : (Fin 3 → ℝ) → ℂ} (hG : TerminalGaussianField μ b g)
    (r : ℝ) (x : Fin 3 → ℝ) :
    let ρ := (condensatePhaseLaw r).prod μ
    Integrable (fun q ↦ ‖terminalDisplacedField q x‖ ^ 2) ρ ∧
      (∫ q, ‖terminalDisplacedField q x‖ ^ 2 ∂ρ) = r ^ 2 + (b : ℝ) := by
  let X (φ : ContinuousMap Position ℂ) := φ (WithLp.toLp 2 x)
  have hX : Measurable X := ContinuousMap.measurable_eval _
  have hMap : μ.map X = circularGaussian b := (hG x x).map_left
  have hRow (z : ℂ) := circularGaussian_displaced_intensity_mean μ X hX b hMap z
  have hMeas : Measurable (fun q : ℂ × ContinuousMap Position ℂ ↦
      terminalDisplacedField q x) :=
    measurable_terminalDisplacedField.comp (measurable_id.prodMk measurable_const)
  refine nonneg_integral_prod_of_constant_rows _ μ (hMeas.norm.pow_const 2)
    (fun _ ↦ sq_nonneg _) (fun z ↦ (hRow z).1) ?_
  filter_upwards [ae_norm_sq_condensatePhaseLaw r] with z hz
  exact (hRow z).2.trans (by rw [hz])

/-- The actual intensity pair moment under the independent phase and
thermal field. Subtracting the product of the means gives the covariance. -/
theorem TerminalGaussianField.displaced_intensity_pair
    {μ : Measure (ContinuousMap Position ℂ)} [IsProbabilityMeasure μ] {b : ℝ≥0}
    {g : (Fin 3 → ℝ) → ℂ} (hG : TerminalGaussianField μ b g)
    (r : ℝ) (x y : Fin 3 → ℝ) :
    let ρ := (condensatePhaseLaw r).prod μ
    Integrable (fun q ↦ ‖terminalDisplacedField q x‖ ^ 2 * ‖terminalDisplacedField q y‖ ^ 2) ρ ∧
      (∫ q, ‖terminalDisplacedField q x‖ ^ 2 * ‖terminalDisplacedField q y‖ ^ 2 ∂ρ) =
        (r ^ 2 + (b : ℝ)) ^ 2 + terminalCoherentIntensityCovariance (r ^ 2) (g (x - y)) := by
  have hRow (z : ℂ) := (hG x y).displaced_intensity_pair
    (ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _) z
  have hMeas (x : Fin 3 → ℝ) : Measurable (fun q : ℂ × ContinuousMap Position ℂ ↦
      ‖terminalDisplacedField q x‖ ^ 2) :=
    (measurable_terminalDisplacedField.comp
      (measurable_id.prodMk measurable_const)).norm.pow_const 2
  refine nonneg_integral_prod_of_constant_rows _ μ ((hMeas x).mul (hMeas y))
    (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun z ↦ (hRow z).1) ?_
  filter_upwards [ae_norm_sq_condensatePhaseLaw r] with z hz
  exact (hRow z).2.trans (by rw [hz])

/-- The covariance in the terminal-count estimate is precisely the
intensity covariance of the fixed-radius phase plus the thermal field. -/
theorem TerminalGaussianField.covariance_displaced_intensity
    {μ : Measure (ContinuousMap Position ℂ)} [IsProbabilityMeasure μ] {b : ℝ≥0}
    {g : (Fin 3 → ℝ) → ℂ} (hG : TerminalGaussianField μ b g)
    (r : ℝ) (x y : Fin 3 → ℝ) :
    covariance (fun q ↦ ‖terminalDisplacedField q x‖ ^ 2)
      (fun q ↦ ‖terminalDisplacedField q y‖ ^ 2) ((condensatePhaseLaw r).prod μ) =
      terminalCoherentIntensityCovariance (r ^ 2) (g (x - y)) := by
  let ρ := (condensatePhaseLaw r).prod μ
  let I (x : Fin 3 → ℝ) (q : ℂ × ContinuousMap Position ℂ) := ‖terminalDisplacedField q x‖ ^ 2
  have hL (x : Fin 3 → ℝ) : MemLp (I x) 2 ρ :=
    (memLp_two_iff_integrable_sq (hG.displaced_intensity_mean r x).1.aestronglyMeasurable).2
      (by simpa only [pow_two] using (hG.displaced_intensity_pair r x x).1)
  rw [covariance_eq_sub (hL x) (hL y)]
  change (∫ q, I x q * I y q ∂ρ) - (∫ q, I x q ∂ρ) * (∫ q, I y q ∂ρ) = _
  rw [(hG.displaced_intensity_pair r x y).2,
    (hG.displaced_intensity_mean r x).2, (hG.displaced_intensity_mean r y).2]
  ring

/-- Terminal-window counts of the physical thermal coherent field have
vanishing normalized mean-square and mean-absolute fluctuations. -/
theorem tendsto_terminalThermalCoherentCount {ι : Type*} {l : Filter ι}
    (s : ι → Set (Fin 3 → ℝ)) (hs : ∀ i, IsCompact (s i))
    (hVolume : Tendsto (fun i ↦ (volume : Measure (Fin 3 → ℝ)).real (s i)) l atTop)
    {β : ℝ} (hβ : 0 < β) {b : ℝ≥0}
    (hb : (b : ℝ) = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)))
    (μ : Measure (ContinuousMap Position ℂ)) [IsProbabilityMeasure μ]
    (hG : TerminalGaussianField μ b (terminalThermalTwoPoint β)) (r : ℝ) :
    let ρ := (condensatePhaseLaw r).prod μ
    let P (i : ι) := coherentPositionMixture ρ (volume.restrict (s i)) terminalDisplacedField
    let d := r ^ 2 + (b : ℝ)
    Tendsto (fun i ↦ ∫ z, ((z.1 : ℝ) / volume.real (s i) - d) ^ 2 ∂P i) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ z, |(z.1 : ℝ) / volume.real (s i) - d| ∂P i) l (𝓝 0) := by
  let c (z : Fin 3 → ℝ) := terminalCoherentIntensityCovariance (r ^ 2) (terminalThermalTwoPoint β z)
  have hc : Measurable c := ((continuous_terminalCoherentIntensityCovariance (r ^ 2)).comp
    (continuous_terminalThermalTwoPoint hβ)).measurable
  have hBound (z : Fin 3 → ℝ) : ‖c z‖ ≤ (b : ℝ) ^ 2 + 2 * r ^ 2 * (b : ℝ) :=
    norm_terminalCoherentIntensityCovariance_le (sq_nonneg _)
      ((norm_terminalThermalTwoPoint_le hβ z).trans_eq hb.symm)
  exact tendsto_terminalCoherentCount _ volume s (fun i ↦ (hs i).measure_lt_top.ne) hVolume
    measurable_terminalDisplacedField (fun i ↦ integrable_terminalDisplacedField_on_compact (hs i))
    hc (by positivity) hBound
    (tendsto_terminalCoherentIntensityCovariance _ (tendsto_terminalThermalTwoPoint β))
    (hG.displaced_intensity_mean r) (hG.displaced_intensity_pair r)

end
end BoseEinstein
