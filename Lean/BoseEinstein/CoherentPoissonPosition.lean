import BoseEinstein.CoherentIsolatedPartnerIntensity
import BoseEinstein.ProductDensities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Position law of a coherent vector

The Born measure of the normalized coherent amplitudes on the labelled
configuration sectors is the finite Poisson position law with intensity
`coherentIntensity μ φ`. The generating functional is invariant under
relabelling, so this description also identifies the unlabelled process.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The position-space component of a normalized coherent vector. -/
def coherentSectorAmplitude (μ : Measure Ω) (φ : Ω → ℂ) (n : ℕ)
    (x : Fin n → Ω) : ℂ :=
  (↑(Real.exp (-(coherentIntensity μ φ).real univ / 2) /
      Real.sqrt (n.factorial : ℝ)) : ℂ) * ∏ i, φ (x i)

theorem coherentSectorAmplitude_relabel (μ : Measure Ω) (φ : Ω → ℂ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Ω) :
    coherentSectorAmplitude μ φ n (x ∘ σ) = coherentSectorAmplitude μ φ n x := by
  unfold coherentSectorAmplitude
  congr 1
  exact Equiv.prod_comp σ (fun i ↦ φ (x i))

theorem measurable_coherentSectorAmplitude (μ : Measure Ω) {φ : Ω → ℂ}
    (hφ : Measurable φ) (n : ℕ) : Measurable (coherentSectorAmplitude μ φ n) :=
  measurable_const.mul (Finset.measurable_fun_prod _ fun i _ ↦ hφ.comp (measurable_pi_apply i))

theorem ofReal_norm_coherentSectorAmplitude_sq (μ : Measure Ω) (φ : Ω → ℂ) (n : ℕ)
    (x : Fin n → Ω) :
    ENNReal.ofReal (‖coherentSectorAmplitude μ φ n x‖ ^ 2) =
      coherentConfigurationWeight (coherentIntensity μ φ) n *
        ∏ i, ENNReal.ofReal (‖φ (x i)‖ ^ 2) := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hexp (a : ℝ) : Real.exp (-a / 2) ^ 2 = Real.exp (-a) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [coherentSectorAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_prod, mul_pow, div_pow, hexp,
    Real.sq_sqrt hfac.le, ENNReal.ofReal_mul (by positivity), coherentConfigurationWeight,
    ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ ↦ sq_nonneg _

/-- The Born measure on labelled configurations in the sector with `n` particles. -/
def coherentSectorPosition (μ : Measure Ω) (φ : Ω → ℂ) (n : ℕ) : Measure (Fin n → Ω) :=
  (Measure.pi fun _ : Fin n ↦ μ).withDensity
    (fun x ↦ ENNReal.ofReal (‖coherentSectorAmplitude μ φ n x‖ ^ 2))

theorem coherentSectorPosition_eq (μ : Measure Ω) [SigmaFinite μ] {φ : Ω → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) (n : ℕ) :
    coherentSectorPosition μ φ n = coherentConfigurationWeight (coherentIntensity μ φ) n •
      Measure.pi (fun _ : Fin n ↦ coherentIntensity μ φ) := by
  let : IsFiniteMeasure (coherentIntensity μ φ) := isFiniteMeasure_coherentIntensity μ φ hφ₂
  have hρ := (hφ.norm.pow_const 2).ennreal_ofReal
  let f (x : Fin n → Ω) := ∏ i, ENNReal.ofReal (‖φ (x i)‖ ^ 2)
  have hf : Measurable f := Finset.measurable_fun_prod Finset.univ fun i _ ↦
    hρ.comp (measurable_pi_apply i)
  rw [coherentSectorPosition]
  simp_rw [ofReal_norm_coherentSectorAmplitude_sq]
  change (Measure.pi fun _ : Fin n ↦ μ).withDensity
      (coherentConfigurationWeight (coherentIntensity μ φ) n • f) = _
  rw [withDensity_smul _ hf]
  congr 1
  exact (prodMeasure_withDensity_eq (fun _ : Fin n ↦ μ)
    (fun _ x ↦ ENNReal.ofReal (‖φ x‖ ^ 2)) (fun _ ↦ (hφ.norm.pow_const 2).ennreal_ofReal)).symm

/-- The disjoint union of all labelled position sectors. -/
abbrev CoherentPositionConfiguration (Ω : Type*) := Σ n : ℕ, Fin n → Ω

theorem measurable_coherentPosition_mk (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun j ↦ Fin j → Ω) n) :=
  Measurable.of_le_map (iInf_le _ n)

theorem measurable_coherentPosition_of_sectors {Y : Type*} [MeasurableSpace Y]
    {F : CoherentPositionConfiguration Ω → Y}
    (hF : ∀ n, Measurable (fun x : Fin n → Ω ↦ F ⟨n, x⟩)) : Measurable F :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr (fun n ↦ hF n hs)

/-- The finite Poisson position measure, with the particles of each sector labelled. -/
def coherentPoissonPosition (ν : Measure Ω) : Measure (CoherentPositionConfiguration Ω) :=
  Measure.sum fun n ↦ Measure.map (Sigma.mk n)
    (coherentConfigurationWeight ν n • Measure.pi fun _ : Fin n ↦ ν)

/-- The full position measurement of a coherent vector agrees sector by sector with
the Poisson position law. -/
theorem coherentPosition_born_eq (μ : Measure Ω) [SigmaFinite μ] {φ : Ω → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) :
    (Measure.sum fun n ↦ Measure.map (Sigma.mk n) (coherentSectorPosition μ φ n)) =
      coherentPoissonPosition (coherentIntensity μ φ) := by
  simp_rw [coherentSectorPosition_eq μ hφ hφ₂, coherentPoissonPosition]

theorem lintegral_coherentPoissonPosition (ν : Measure Ω)
    {F : CoherentPositionConfiguration Ω → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂coherentPoissonPosition ν =
      ∑' n, coherentConfigurationWeight ν n *
        ∫⁻ x : Fin n → Ω, F ⟨n, x⟩ ∂Measure.pi (fun _ ↦ ν) := by
  rw [coherentPoissonPosition, lintegral_sum_measure]
  congr 1
  funext n
  rw [lintegral_map hF (measurable_coherentPosition_mk n), lintegral_smul_measure, smul_eq_mul]

/-- The total number of particles has the Poisson mass function. -/
theorem lintegral_coherentPoissonPosition_count (ν : Measure Ω) [IsFiniteMeasure ν]
    (F : ℕ → ℝ≥0∞) :
    (∫⁻ z, F z.1 ∂coherentPoissonPosition ν) =
      ∑' n, coherentConfigurationWeight ν n * ν univ ^ n * F n := by
  have hF : Measurable (fun z : CoherentPositionConfiguration Ω ↦ F z.1) := by
    refine measurable_coherentPosition_of_sectors fun n ↦ ?_
    change Measurable (fun _ : Fin n → Ω ↦ F n)
    exact measurable_const
  rw [lintegral_coherentPoissonPosition ν hF]
  simp only [lintegral_const, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact tsum_congr fun n ↦ by ac_rfl

theorem coherentConfigurationWeight_tsum_pow (ν : Measure Ω) {r : ℝ≥0∞}
    (hr : r ≠ ∞) :
    (∑' n, coherentConfigurationWeight ν n * r ^ n) =
      ENNReal.ofReal (Real.exp (r.toReal - ν.real univ)) := by
  let a := r.toReal
  let c := Real.exp (-ν.real univ)
  have hTerm (n : ℕ) : coherentConfigurationWeight ν n * r ^ n =
      ENNReal.ofReal (c * (a ^ n / (n.factorial : ℝ))) := by
    rw [coherentConfigurationWeight,
      ← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [a, c]
    ring
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((Real.summable_pow_div_factorial a).mul_left c), tsum_mul_left]
  have hExp : (∑' n : ℕ, a ^ n / (n.factorial : ℝ)) = Real.exp a := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp a).tsum_eq
  rw [hExp, ← Real.exp_add]
  congr 2
  dsimp only [a, c]
  ring

/-- The multiplicative generating functional of the labelled position law. -/
theorem coherentPoissonPosition_generating (ν : Measure Ω) [IsFiniteMeasure ν]
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (hfin : (∫⁻ x, g x ∂ν) ≠ ∞) :
    (∫⁻ z, ∏ i, g (z.2 i) ∂coherentPoissonPosition ν) =
      ENNReal.ofReal (Real.exp ((∫⁻ x, g x ∂ν).toReal - ν.real univ)) := by
  have hF : Measurable (fun z : CoherentPositionConfiguration Ω ↦ ∏ i, g (z.2 i)) := by
    refine measurable_coherentPosition_of_sectors fun n ↦ ?_
    change Measurable (fun x : Fin n → Ω ↦ ∏ i, g (x i))
    exact Finset.measurable_fun_prod Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i)
  rw [lintegral_coherentPoissonPosition ν hF]
  simp_rw [lintegral_fintype_prod_ennreal (fun _ ↦ ν) (fun _ ↦ g) (fun _ ↦ hg),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact coherentConfigurationWeight_tsum_pow ν hfin

instance isProbabilityMeasure_coherentPoissonPosition (ν : Measure Ω) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (coherentPoissonPosition ν) := by
  constructor
  have h := coherentPoissonPosition_generating ν (g := fun _ ↦ 1) measurable_const
    (by simp)
  simpa [Measure.real] using h

/-- The squared norms of the bosonic sector amplitudes sum to one. -/
theorem coherentSectorAmplitude_normalized (μ : Measure Ω) [SigmaFinite μ] {φ : Ω → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) :
    (∑' n : ℕ, ∫⁻ x : Fin n → Ω, ENNReal.ofReal (‖coherentSectorAmplitude μ φ n x‖ ^ 2)
      ∂Measure.pi (fun _ ↦ μ)) = 1 := by
  let : IsFiniteMeasure (coherentIntensity μ φ) := isFiniteMeasure_coherentIntensity μ φ hφ₂
  have h : coherentPoissonPosition (coherentIntensity μ φ) univ = 1 := measure_univ
  rw [← coherentPosition_born_eq μ hφ hφ₂, Measure.sum_apply _ MeasurableSet.univ] at h
  refine (tsum_congr fun n ↦ ?_).trans h
  rw [Measure.map_apply (measurable_coherentPosition_mk n) MeasurableSet.univ, preimage_univ,
    coherentSectorPosition, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

end
end BoseEinstein
