import BoseEinstein.ScatteringTrialGaussianIntensityMoments
import BoseEinstein.CoherentPoissonPositionFactorial

/-! The actual displaced Weyl position law has finite first and third number moments. -/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal
open private scatteringTorusCoxKernel measurable_scatteringTorusCoxKernel
  from BoseEinstein.ScatteringTrialFullGaussianPosition

noncomputable section

private theorem count_cubed_le_factorial (n : ℕ) :
    (n : ℝ) ^ 3 ≤ 27 + 27 * (n.descFactorial 3 : ℝ) := by
  by_cases hn : 3 ≤ n
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 2 ≤ n := by omega
    have h1 : 1 ≤ n := by omega
    have hFact : (n.descFactorial 3 : ℝ) = ((n : ℝ) - 2) * (((n : ℝ) - 1) * n) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ, show (2 : ℕ) = 1 + 1 from rfl,
        Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_sub h1]
      norm_num
    rw [hFact]
    calc
      _ = (n : ℝ) * ((n : ℝ) * n) := by ring
      _ ≤ (3 * ((n : ℝ) - 2)) * ((3 * ((n : ℝ) - 1)) * (3 * (n : ℝ))) := by
        gcongr <;> linarith
      _ ≤ _ := by linarith
  · have h : (n : ℝ) ≤ 3 := by exact_mod_cast (lt_of_not_ge hn).le
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) h 3
    exact (hp.trans_eq (by norm_num)).trans (le_add_of_nonneg_right (by positivity))

private theorem lintegral_coherentPoissonPosition_count_cube_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] :
    (∫⁻ x : CoherentPositionConfiguration Ω, ENNReal.ofReal ((x.1 : ℝ) ^ 3) ∂coherentPoissonPosition ν) ≤
      27 + 27 * ν Set.univ ^ 3 := by
  let A (x : CoherentPositionConfiguration Ω) := coherentPositionFactorialObservable 3 (fun _ ↦ 1) x
  have hA (x : CoherentPositionConfiguration Ω) : A x = (x.1.descFactorial 3 : ℝ≥0∞) := by
    dsimp only [A]
    rw [coherentPositionFactorialObservable, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hM : Measurable A := measurable_coherentPositionFactorialObservable 3 measurable_const
  have hInt : (∫⁻ x, A x ∂coherentPoissonPosition ν) = ν Set.univ ^ 3 := by
    rw [coherentPoissonPosition_factorial ν 3 measurable_const, lintegral_const, one_mul, Measure.pi_univ]
    simp
  calc
    _ ≤ ∫⁻ x, 27 + 27 * A x ∂coherentPoissonPosition ν := lintegral_mono fun x ↦ by
      have h := ENNReal.ofReal_le_ofReal (count_cubed_le_factorial x.1)
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ← hA] at h
      simpa using h
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hM, hInt]

local instance (L : SideLength) : MeasurableSpace (ScatteringTorusOrbital L) := borel _
local instance (L : SideLength) : BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

set_option maxHeartbeats 1100000 in
/-- The finite third moment needed by dominated summation holds for the
full physical displaced Weyl state. -/
theorem lintegral_weylDisplacedThermalPosition_count_cube_ne_top (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal ((x.1 : ℝ) ^ 3)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤ := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let Q (x : CoherentPositionConfiguration (Torus L)) := ENNReal.ofReal ((x.1 : ℝ) ^ 3)
  let ν (z : Mode → ℂ) := scatteringMassiveGaussianIntensity L D z
  have hQ : Measurable Q := measurable_coherentPosition_of_sectors (fun n ↦ by
    change Measurable (fun _ : Fin n → Torus L ↦ ENNReal.ofReal ((n : ℝ) ^ 3))
    exact measurable_const)
  have hOrb : AEMeasurable (fun z ↦ scatteringTorusShift L D + scatteringTorusOrbital L z) μ :=
    (continuous_const.add continuous_id).measurable.comp_aemeasurable (aemeasurable_scatteringTorusOrbital L hβ hm)
  have hKernel : AEMeasurable (fun z ↦ coherentPoissonPosition (ν z)) μ :=
    (measurable_scatteringTorusCoxKernel L).comp_aemeasurable hOrb
  have hMass : AEMeasurable (fun z ↦ (ν z Set.univ) ^ 3) μ := by
    have hM : Measurable (fun u : ScatteringTorusOrbital L ↦ ENNReal.ofReal (‖u‖ ^ 2) ^ 3) :=
      (continuous_norm.pow 2).measurable.ennreal_ofReal.pow_const 3
    simpa only [ν, scatteringMassiveGaussianIntensity_mass_eq, Function.comp_def] using hM.comp_aemeasurable hOrb
  change (∫⁻ x, Q x ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤
  rw [weylDisplacedThermalPosition_eq_gaussianCox L hβ hm hD, scatteringMassiveGaussianCoxPosition]
  change (∫⁻ x, Q x ∂μ.bind (fun z ↦ coherentPoissonPosition (ν z))) ≠ ⊤
  rw [Measure.lintegral_bind hKernel hQ.aemeasurable]
  have hBound : (∫⁻ z, (∫⁻ x, Q x ∂coherentPoissonPosition (ν z)) ∂μ) ≤
      ∫⁻ z, 27 + 27 * (ν z Set.univ) ^ 3 ∂μ :=
    lintegral_mono (fun z ↦ lintegral_coherentPoissonPosition_count_cube_le (ν z))
  refine ne_top_of_le_ne_top ?_ hBound
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul'' _ hMass]
  exact ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top (by norm_num)
    (lintegral_scatteringMassiveGaussianIntensity_mass_cube_ne_top L hβ hm)⟩

/-- The same argument gives the first moment required for the physical
Fock spectral trial. -/
theorem lintegral_weylDisplacedThermalPosition_count_ne_top (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal (x.1 : ℝ)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (lintegral_weylDisplacedThermalPosition_count_cube_ne_top L hβ hm hD) ?_
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  cases x.1 with
  | zero => simp
  | succ n =>
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact (pow_one _).symm.trans_le (pow_le_pow_right₀ hn (by decide : 1 ≤ 3))

end
end BoseEinstein
