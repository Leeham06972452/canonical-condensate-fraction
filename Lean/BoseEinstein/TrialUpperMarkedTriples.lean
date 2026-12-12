import BoseEinstein.ScatteringTrialWeylMarkedTuples
import BoseEinstein.ScatteringTrialOrderedLists
import BoseEinstein.ScatteringTrialHardSphereSmoothCosts
import BoseEinstein.ScatteringTrialBoundedSmoothCosts
import BoseEinstein.CoherentPoissonPositionMixture
import BoseEinstein.ScatteringTrialConstantModePosition
import BoseEinstein.ScatteringTrialGaussianIntensityMoments
import BoseEinstein.CircularGaussianQuartic
import BoseEinstein.TrialUpperMarkedPairs

/-!
# Marked triple estimates for the scattering upper trial

A uniform sixth-moment bound controls the factorial moment on three
positions. In the normalized Jastrow estimate this bounds the cross terms
by one torus volume times the square of the integrated pair gradient.
-/

namespace BoseEinstein

open Filter MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

private theorem lintegral_pi_succ_first {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] (n : ℕ) {F : (Fin (n + 1) → Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F X ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
      ∫⁻ x, ∫⁻ Y : Fin n → Ω, F (Fin.cons (α := fun _ ↦ Ω) x Y)
        ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
  have hP : Measurable (fun p : Ω × (Fin n → Ω) ↦ F (E.symm p)) := hF.comp E.symm.measurable
  rw [hE.lintegral_map_equiv F E.symm, lintegral_prod _ hP.aemeasurable]
  simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, cast_eq]


open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition
open private lintegral_vacuumHusimi_norm_six from BoseEinstein.ScatteringTrialGaussianIntensityMoments
open private vacuumHusimi_eq_circularGaussian lintegral_le_of_eventually_setwise_bound
  massiveIdealBoxDensity_eq_coherentVariance from BoseEinstein.TrialUpperMarkedPairs
open private tendsto_weylTruncatedPosition_apply from BoseEinstein.ScatteringTrialFullGaussianPosition
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition
open private eventually_hardSphereTrialApprox_periodicGradient_bound from BoseEinstein.ScatteringTrialHardSphereSmoothCosts

local instance trialUpperMarkedTriplesTorusNegInvariant (L : SideLength) : IsNegInvariant (volume : Measure (Torus L)) where
  neg_eq_self := (measurePreserving_pi
    (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
    (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
    (fun _ ↦ measurePreserving_neg (volume : Measure (AddCircle L.val)))).map_eq

private theorem three_intensities_le_mean_cubes (a b c : ℝ≥0∞)
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    a * b * c ≤ (3 : ℝ≥0∞)⁻¹ * (a ^ 3 + b ^ 3 + c ^ 3) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  have h (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      x * y * z ≤ (3 : ℝ)⁻¹ * (x ^ 3 + y ^ 3 + z ^ 3) := by
    have he : 2 * (x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z) =
        (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
    have hn : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
    norm_num at *
    linarith
  have hNN : a * b * c ≤ (3 : ℝ≥0)⁻¹ * (a ^ 3 + b ^ 3 + c ^ 3) := by
    exact_mod_cast h a b c a.2 b.2 c.2
  simpa only [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0),
    ENNReal.coe_ofNat, ENNReal.coe_add, ENNReal.coe_pow] using (ENNReal.coe_le_coe.2 hNN)

/-- Three intensities at arbitrary correlated points are controlled by the
uniform bound on their individual cubic moments. -/
theorem scatteringTrial_lintegral_tripleIntensity_le {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {w : Ω → X → ℝ≥0∞} {C : ℝ≥0∞}
    (hw : ∀ x, Measurable (fun z ↦ w z x)) (hfin : ∀ z x, w z x ≠ ⊤)
    (hC : ∀ x, (∫⁻ z, w z x ^ 3 ∂μ) ≤ C) (x y t : X) :
    (∫⁻ z, w z x * w z y * w z t ∂μ) ≤ C := by
  calc
    _ ≤ ∫⁻ z, (3 : ℝ≥0∞)⁻¹ * (w z x ^ 3 + w z y ^ 3 + w z t ^ 3) ∂μ :=
      lintegral_mono (fun z ↦ three_intensities_le_mean_cubes _ _ _
        (hfin z x) (hfin z y) (hfin z t))
    _ = (3 : ℝ≥0∞)⁻¹ * ((∫⁻ z, w z x ^ 3 ∂μ) + (∫⁻ z, w z y ^ 3 ∂μ) +
      (∫⁻ z, w z t ^ 3 ∂μ)) := by
      have hM : Measurable (fun z ↦ w z x ^ 3 + w z y ^ 3 + w z t ^ 3) :=
        (((hw x).pow_const 3).add ((hw y).pow_const 3)).add ((hw t).pow_const 3)
      rw [lintegral_const_mul _ hM]
      have hXY : Measurable (fun z ↦ w z x ^ 3 + w z y ^ 3) :=
        ((hw x).pow_const 3).add ((hw y).pow_const 3)
      rw [lintegral_add_left hXY, lintegral_add_left ((hw x).pow_const 3)]
    _ ≤ (3 : ℝ≥0∞)⁻¹ * (C + C + C) := by gcongr <;> apply hC
    _ = C := by
      rw [show C + C + C = 3 * C by rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]; simp [add_mul],
        ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private theorem circularGaussian_eq_map_sqrt (b : ℝ≥0) :
    circularGaussian b = (circularGaussian 1).map (fun z : ℂ ↦ Real.sqrt b • z) := by
  let c := Real.sqrt (b : ℝ)
  let S (t : ℝ) := c * t
  let e := Complex.equivRealProdCLM.symm
  have hSm : Measurable S := by unfold S; fun_prop
  have hE : Measurable e := e.continuous.measurable
  have hC : Measurable (fun z : ℂ ↦ c • z) := by fun_prop
  have hScale : (gaussianReal 0 (1 / 2)).map S = gaussianReal 0 (b / 2) := by
    change (gaussianReal 0 (1 / 2)).map (c * ·) = _
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mk, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    simp [show c ^ 2 = b from Real.sq_sqrt b.2, div_eq_mul_inv]
  unfold circularGaussian
  rw [Measure.map_map hC hE, ← hScale, map_prod_map _ _ hSm hSm,
    Measure.map_map hE (hSm.prodMap hSm)]
  congr 1
  funext p
  change e (c • p) = c • e p
  exact e.map_smul c p

private theorem lintegral_circularGaussian_norm_six (hVac : numberStateHusimiMeasure 0 = circularGaussian 1)
    (b : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 6) ∂circularGaussian b) = (b : ℝ≥0∞) ^ 3 * 6 := by
  let c := Real.sqrt (b : ℝ)
  have hN : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 6)) := by fun_prop
  rw [circularGaussian_eq_map_sqrt, ← hVac, lintegral_map hN (by fun_prop)]
  have hb : 0 ≤ (b : ℝ) := b.2
  have hc₂ : c ^ 2 = (b : ℝ) := Real.sq_sqrt hb
  have hEq (z : ℂ) : ENNReal.ofReal (‖c • z‖ ^ 6) =
      (b : ℝ≥0∞) ^ 3 * ENNReal.ofReal (‖z‖ ^ 6) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show c ^ 6 = (b : ℝ) ^ 3 by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hc₂],
      ENNReal.ofReal_mul (pow_nonneg hb 3), ENNReal.ofReal_pow hb, ENNReal.ofReal_coe_nnreal]
  change (∫⁻ z, ENNReal.ofReal (‖c • z‖ ^ 6) ∂numberStateHusimiMeasure 0) = _
  simp_rw [hEq]
  rw [lintegral_const_mul _ hN, lintegral_vacuumHusimi_norm_six]

private theorem norm_add_six_le (z w : ℂ) :
    ‖z + w‖ ^ 6 ≤ 64 * (‖z‖ ^ 6 + ‖w‖ ^ 6) := by
  let A := ‖z‖
  let B := ‖w‖
  have h : ‖z + w‖ ≤ 2 * max A B :=
    (norm_add_le z w).trans (by linarith [le_max_left A B, le_max_right A B])
  calc
    _ ≤ (2 * max A B) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h 6
    _ = 64 * (max A B) ^ 6 := by rw [mul_pow]; norm_num
    _ ≤ _ := by
      rcases le_total A B with h | h
      · rw [max_eq_right h]
        gcongr
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        gcongr
        exact le_add_of_nonneg_right (by positivity)

private theorem lintegral_circularGaussian_shift_six_le
    (hVac : numberStateHusimiMeasure 0 = circularGaussian 1) {D : ℝ} (hD : 0 ≤ D) (b : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal (‖(Real.sqrt D : ℂ) + z‖ ^ 6) ∂circularGaussian b) ≤
      ENNReal.ofReal (64 * (D ^ 3 + 6 * (b : ℝ) ^ 3)) := by
  have hNorm : ‖(Real.sqrt D : ℂ)‖ ^ 6 = D ^ 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hD]
  calc
    _ ≤ ∫⁻ z, (64 : ℝ≥0∞) * (ENNReal.ofReal (D ^ 3) + ENNReal.ofReal (‖z‖ ^ 6)) ∂circularGaussian b :=
      lintegral_mono (fun z ↦ by
        have h := ENNReal.ofReal_le_ofReal (norm_add_six_le (Real.sqrt D : ℂ) z)
        rwa [hNorm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64),
          ENNReal.ofReal_add (pow_nonneg hD _) (pow_nonneg (norm_nonneg _) _), ENNReal.ofReal_ofNat] at h)
    _ = _ := by
      have hM : Measurable (fun z : ℂ ↦ ENNReal.ofReal (D ^ 3) + ENNReal.ofReal (‖z‖ ^ 6)) := by fun_prop
      rw [lintegral_const_mul _ hM, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_circularGaussian_norm_six hVac, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_add (pow_nonneg hD _) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (show 0 ≤ (b : ℝ) from b.2),
        ENNReal.ofReal_coe_nnreal, mul_comm (6 : ℝ≥0∞)]
private theorem lintegral_pi_triple_gradient (L : SideLength)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : Fin 3 → Torus L, g (x 0 - x 1) * g (x 0 - x 2) ∂Measure.pi (fun _ ↦ volume)) =
      (volume : Measure (Torus L)) univ * (∫⁻ y, g y) ^ 2 := by
  let μ : Measure (Torus L) := volume
  have h (n : ℕ) (i j : Fin n) : Measurable (fun x : Fin n → Torus L ↦ g (x i - x j)) :=
    hg.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hM : Measurable (fun x : Fin 3 → Torus L ↦ g (x 0 - x 1) * g (x 0 - x 2)) :=
    (h 3 0 1).mul (h 3 0 2)
  rw [lintegral_pi_succ_first μ 2 hM]
  have hRow (x : Torus L) :
      (∫⁻ Y : Fin 2 → Torus L, g (x - Y 0) * g (x - Y 1) ∂Measure.pi (fun _ ↦ μ)) =
      (∫⁻ y, g y ∂μ) ^ 2 := by
    have hSub : Measurable (fun y : Torus L ↦ g (x - y)) := hg.comp (measurable_const.sub measurable_id)
    have hM' : Measurable (fun Y : Fin 2 → Torus L ↦ g (x - Y 0) * g (x - Y 1)) :=
      (hSub.comp (measurable_pi_apply 0)).mul (hSub.comp (measurable_pi_apply 1))
    rw [lintegral_pi_succ_first μ 1 hM']
    have hOne : (∫⁻ Y : Fin 1 → Torus L, g (x - Y 0) ∂Measure.pi (fun _ ↦ μ)) =
        (∫⁻ y, g y ∂μ) := by
      exact ((measurePreserving_funUnique μ (Fin 1)).lintegral_comp hSub).trans
        (lintegral_sub_left_eq_self g x)
    change (∫⁻ y, ∫⁻ Y : Fin 1 → Torus L, g (x - y) * g (x - Y 0)
      ∂Measure.pi (fun _ ↦ μ) ∂μ) = _
    have hSubOne : Measurable (fun Y : Fin 1 → Torus L ↦ g (x - Y 0)) :=
      hSub.comp (measurable_pi_apply 0)
    simp_rw [lintegral_const_mul _ hSubOne, hOne]
    rw [lintegral_mul_const _ hSub, lintegral_sub_left_eq_self g x, pow_two]
  change (∫⁻ x, ∫⁻ Y : Fin 2 → Torus L, g (x - Y 0) * g (x - Y 1)
    ∂Measure.pi (fun _ ↦ μ) ∂μ) = _
  simp_rw [hRow, lintegral_const]
  exact mul_comm _ _

/-- A uniformly bounded third factorial density gives the reference
triple bound in the exact ordered-embedding convention of the
physical Jastrow energy. -/
theorem ScatteringTrialProfile.factorialTriple_le {L : SideLength} (f : ScatteringTrialProfile L)
    (μ : Measure (CoherentPositionConfiguration (Torus L)))
    {ρ : (Fin 3 → Torus L) → ℝ≥0∞} {C : ℝ≥0∞} (hρ : ∀ X, ρ X ≤ C)
    (hFactorial : (∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X ∂μ) =
      ∫⁻ X, ρ X * f.markedTripleKernel X ∂Measure.pi (fun _ ↦ volume)) :
    (∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X ∂μ) ≤
      (volume : Measure (Torus L)) univ * C *
        (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ^ 2 := by
  let g (x : Torus L) := ENNReal.ofReal (f.pairGradient x)
  have hG : Measurable g := f.measurable_pairGradient.ennreal_ofReal
  have hK (X : Fin 3 → Torus L) : f.markedTripleKernel X = g (X 0 - X 1) * g (X 0 - X 2) :=
    ENNReal.ofReal_mul (norm_nonneg _)
  rw [hFactorial]
  calc
    _ ≤ ∫⁻ X, C * f.markedTripleKernel X ∂Measure.pi (fun _ ↦ volume) :=
      lintegral_mono fun X ↦ mul_le_mul_of_nonneg_right (hρ X) bot_le
    _ = _ := by
      rw [lintegral_const_mul _ f.measurable_markedTripleKernel]
      simp_rw [hK]
      rw [lintegral_pi_triple_gradient L hG]
      ac_rfl

/-- A sixth-moment bound for the coherent field yields the physical
three-particle factorial bound without any independence across positions. -/
theorem ScatteringTrialProfile.coherentMixture_factorialTriple_le {L : SideLength}
    (f : ScatteringTrialProfile L) {A : Type*} [MeasurableSpace A]
    (η : Measure A) [SigmaFinite η] {φ : A → Torus L → ℂ}
    (hφ : Measurable (fun q : A × Torus L ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2))
    {C : ℝ≥0∞} (hC : ∀ x, (∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 6) ∂η) ≤ C) :
    (∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X
      ∂coherentPositionMixture η volume φ) ≤
      (volume : Measure (Torus L)) univ * C *
        (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ^ 2 := by
  let w (a : A) (x : Torus L) := ENNReal.ofReal (‖φ a x‖ ^ 2)
  have hw (x : Torus L) : Measurable (fun a ↦ w a x) :=
    ((hφ.comp measurable_prodMk_right).norm.pow_const 2).ennreal_ofReal
  have hW (x : Torus L) : (∫⁻ a, w a x ^ 3 ∂η) ≤ C := by
    simp_rw [w, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
    exact hC x
  apply f.factorialTriple_le _ (ρ := fun X ↦ ∫⁻ a, ∏ i, w a (X i) ∂η)
  · intro X
    exact (lintegral_congr fun a ↦ Fin.prod_univ_three (fun i ↦ w a (X i))).le.trans
      (scatteringTrial_lintegral_tripleIntensity_le hw (fun _ _ ↦ ENNReal.ofReal_ne_top)
        hW (X 0) (X 1) (X 2))
  · exact coherentPositionMixture_factorial_density η volume hφ hφ₂ 3 f.measurable_markedTripleKernel
/-- Uniform bound for the physical finite-mode triple factorial
observable from the circular Gaussian law at each point. -/
theorem ScatteringTrialProfile.truncatedWeyl_factorialTriple_le {L : SideLength}
    (f : ScatteringTrialProfile L) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    {β m D B : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    (hVac : numberStateHusimiMeasure 0 = circularGaussian 1)
    (b : ℝ≥0) (hB : (b : ℝ) ≤ B)
    (hMarginal : ∀ x : Torus L,
      (scatteringFiniteModeCoherentLaw (fun k : A ↦ massiveIdealModeWeight L β m k.val)).map
        (fun z ↦ scatteringFiniteModeAmplitude L A z x) = circularGaussian b) :
    (∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X
      ∂weylDisplacedThermalTruncatedPosition L hβ hm D A) ≤
      (volume : Measure (Torus L)) univ * ENNReal.ofReal (64 * (D ^ 3 + 6 * B ^ 3)) *
        (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ^ 2 := by
  let η := scatteringFiniteModeCoherentLaw (fun k : A ↦ massiveIdealModeWeight L β m k.val)
  let φ (z : A → ℂ) (x : Torus L) := (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x
  have hφ : Measurable (fun q : (A → ℂ) × Torus L ↦ φ q.1 q.2) :=
    (continuous_const.add (continuous_scatteringFiniteModeAmplitude L A)).measurable
  have hφ₂ (a : A → ℂ) : Integrable (fun x ↦ ‖φ a x‖ ^ 2) := by
    have hc : Continuous (φ a) :=
      continuous_const.add ((continuous_scatteringFiniteModeAmplitude L A).comp (continuous_const.prodMk continuous_id))
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC (x : Torus L) : (∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 6) ∂η) ≤
      ENNReal.ofReal (64 * (D ^ 3 + 6 * B ^ 3)) := by
    let Q (z : ℂ) := ENNReal.ofReal (‖(Real.sqrt D : ℂ) + z‖ ^ 6)
    have hQ : Measurable Q := by unfold Q; fun_prop
    have hx : Measurable (fun z : A → ℂ ↦ scatteringFiniteModeAmplitude L A z x) :=
      (continuous_scatteringFiniteModeAmplitude L A).measurable.comp (measurable_id.prodMk measurable_const)
    change (∫⁻ a, Q (scatteringFiniteModeAmplitude L A a x) ∂η) ≤ _
    rw [← lintegral_map hQ hx, show η.map (fun z ↦ scatteringFiniteModeAmplitude L A z x) =
      circularGaussian b from hMarginal x]
    refine (lintegral_circularGaussian_shift_six_le hVac hD b).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  rw [weylDisplacedThermalTruncatedPosition_eq_cox L A hA hβ hm hD]
  change (∫⁻ X, _ ∂η.bind (fun z ↦ coherentPoissonPosition (coherentIntensity volume (φ z)))) ≤ _
  rw [← coherentPositionMixture_eq η volume hφ hφ₂]
  exact f.coherentMixture_factorialTriple_le η hφ hφ₂ hC
/-- The actual infinite-mode Weyl law has the same third factorial
bound as its finite Gaussian Cox truncations. -/
theorem ScatteringTrialProfile.weyl_factorialTriple_le {L : SideLength} (f : ScatteringTrialProfile L)
    {β m D B : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    (hB : massiveIdealBoxDensity L β m ≤ B) :
    (∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X
      ∂weylDisplacedThermalPosition L hβ hm D) ≤
      (volume : Measure (Torus L)) univ * ENNReal.ofReal (64 * (D ^ 3 + 6 * B ^ 3)) *
        (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ^ 2 := by
  refine lintegral_le_of_eventually_setwise_bound (l := atTop)
    (fun _ hs ↦ tendsto_weylTruncatedPosition_apply L hβ hm D hs) ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Mode)] with A hA
  let q (k : Mode) := massiveIdealModeWeight L β m k
  let bA := (∑ k : A, q k.val / (1 - q k.val)) / L.val ^ 3
  have hq₀ (k : Mode) : 0 ≤ q k := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).1.le
  have hq₁ (k : Mode) : q k < 1 := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).2
  have hnonneg (k : Mode) : 0 ≤ q k / (1 - q k) := div_nonneg (hq₀ k) (sub_pos.2 (hq₁ k)).le
  have hbA : 0 ≤ bA := div_nonneg (Finset.sum_nonneg (fun k _ ↦ hnonneg k.val)) (pow_nonneg L.property.le _)
  have hbb : bA ≤ massiveIdealBoxDensity L β m := by
    rw [massiveIdealBoxDensity_eq_coherentVariance L hβ hm]
    apply div_le_div_of_nonneg_right _ (pow_nonneg L.property.le _)
    rw [Finset.sum_coe_sort A (fun k ↦ q k / (1 - q k))]
    exact (summable_massiveIdealCoherentVariance L hβ hm).sum_le_tsum A (fun k _ ↦ hnonneg k)
  have hB' : (bA.toNNReal : ℝ) ≤ B := (Real.coe_toNNReal bA hbA).symm ▸ (hbb.trans hB)
  exact f.truncatedWeyl_factorialTriple_le A (hA (Finset.mem_singleton_self 0)) hβ hm hD
    vacuumHusimi_eq_circularGaussian bA.toNNReal hB'
    (map_scatteringFiniteModeAmplitude L A (fun k : A ↦ q k.val)
      (fun k ↦ hq₀ k.val) (fun k ↦ hq₁ k.val))
/-- The marked-deletion inequality and the reference third factorial
bound imply the normalized physical triple cost. -/
theorem ScatteringTrialProfile.markedTriple_le_of_factorialTriple {L : SideLength}
    (f : ScatteringTrialProfile L) (μ : Measure (CoherentPositionConfiguration (Torus L)))
    [IsProbabilityMeasure μ] {C G : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hGrad : (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ≤ ENNReal.ofReal G) :
    let Z := ∫ X, f.factor X.1 X.2 ^ 2 ∂μ
    let F := ∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X ∂μ
    (∫⁻ X, ENNReal.ofReal (f.markedTripleCost X.1 X.2) ∂μ) ≤ ENNReal.ofReal Z * F →
    F ≤ (volume : Measure (Torus L)) univ * ENNReal.ofReal C *
      (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ^ 2 →
    (∫⁻ X, ENNReal.ofReal (f.markedTripleCost X.1 X.2) ∂μ) ≤
      ENNReal.ofReal (Z * (L.val ^ 3 * C * G ^ 2)) := by
  intro Z F hDelete hFactorial
  have hZ : 0 ≤ Z := integral_nonneg (fun _ ↦ sq_nonneg _)
  refine hDelete.trans (mul_le_mul_of_nonneg_left hFactorial bot_le |>.trans ?_)
  have hL : 0 ≤ L.val ^ 3 := pow_nonneg L.property.le _
  rw [torus_volume_univ, ENNReal.ofReal_mul hZ, ENNReal.ofReal_mul (mul_nonneg hL hC),
    ENNReal.ofReal_mul hL, ENNReal.ofReal_pow hG]
  gcongr

/-- A gradient mass of order the square of the scattering length gives
the quartic error in the trial specific energy. -/
theorem ScatteringTrialProfile.markedTriple_le_quartic {L : SideLength}
    (f : ScatteringTrialProfile L) (μ : Measure (CoherentPositionConfiguration (Torus L)))
    [IsProbabilityMeasure μ] {C A u : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hGrad : (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ≤ ENNReal.ofReal (A * u ^ 2)) :
    let Z := ∫ X, f.factor X.1 X.2 ^ 2 ∂μ
    let F := ∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X ∂μ
    (∫⁻ X, ENNReal.ofReal (f.markedTripleCost X.1 X.2) ∂μ) ≤ ENNReal.ofReal Z * F →
    F ≤ (volume : Measure (Torus L)) univ * ENNReal.ofReal C *
      (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ^ 2 →
    (∫⁻ X, ENNReal.ofReal (f.markedTripleCost X.1 X.2) ∂μ) ≤
      ENNReal.ofReal (Z * (L.val ^ 3 * (C * A ^ 2) * u ^ 4)) := by
  intro Z F hDelete hFactorial
  have h := f.markedTriple_le_of_factorialTriple μ hC (mul_nonneg hA (sq_nonneg u)) hGrad hDelete hFactorial
  convert h using 2; ring

private theorem deletedFactor_comp_equiv {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] [NormedAddCommGroup E]
    {f : E → ℝ} (hf : ∀ x, f (-x) = f x) (X : ι → E) (e : κ ≃ ι) (S : Finset κ) :
    scatteringTrialDeletedFactor f (X ∘ e) S =
      scatteringTrialDeletedFactor f X (S.image e) := by
  classical
  let R := {i : κ // i ∈ Sᶜ}
  let r : R ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩
  have hR : (Finset.univ.image r)ᶜ = S := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · intro hi
      by_contra hn
      exact hi ⟨i, Finset.mem_compl.mpr hn⟩ rfl
    · intro hi j hj
      change j.val = i at hj
      exact (Finset.mem_compl.mp j.property) (hj.symm ▸ hi)
  have hE : (Finset.univ.image (r.trans e.toEmbedding))ᶜ = S.image e := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    have hj := Finset.ext_iff.mp hR j
    simp [Finset.mem_image, r, e.injective.eq_iff] at hj ⊢
    exact hj
  calc
    _ = scatteringTrialFactor f ((X ∘ e) ∘ r) := by
      rw [scatteringTrialFactor_comp_embedding_eq_deletedFactor hf (X ∘ e) r, hR]
    _ = scatteringTrialFactor f (X ∘ r.trans e.toEmbedding) := rfl
    _ = _ := by
      rw [scatteringTrialFactor_comp_embedding_eq_deletedFactor hf X (r.trans e.toEmbedding), hE]

/-- The particle configuration obtained by enumerating the slots of the recorded lists. -/
abbrev flattenScatteringTrialLists {E : Type*} {n : ℕ}
    (x : Fin n → ScatteringTrialOrderedList E) : CoherentPositionConfiguration E :=
  ⟨Fintype.card (ScatteringTrialParticleLabel Sigma.fst x),
    scatteringTrialParticlePosition Sigma.fst Sigma.snd x ∘ (Fintype.equivFin _).symm⟩

/-- Ordered tuple test weighted by the Jastrow product on the remaining particles. -/
def scatteringTrialDeletedFactorObservable {E : Type*} [NormedAddCommGroup E] (r : ℕ)
    (K : (Fin r → E) → ℝ≥0∞) (f : E → ℝ) (X : CoherentPositionConfiguration E) : ℝ≥0∞ :=
  ∑ e : Fin r ↪ Fin X.1, K (X.2 ∘ e) *
    ENNReal.ofReal (scatteringTrialDeletedFactor f X.2 (Finset.univ.image e) ^ 2)

set_option backward.isDefEq.respectTransparency false in
private theorem flattenScatteringTrialLists_mark {E : Type*} [NormedAddCommGroup E]
    (r : ℕ) (K : (Fin r → E) → ℝ≥0∞) {f : E → ℝ} (hf : ∀ x, f (-x) = f x)
    {n : ℕ} (x : Fin n → ScatteringTrialOrderedList E) :
    let P := scatteringTrialParticlePosition Sigma.fst Sigma.snd x
    let ι := ScatteringTrialParticleLabel Sigma.fst x
    scatteringTrialDeletedFactorObservable r K f (flattenScatteringTrialLists x) =
      ∑ e : Fin r ↪ ι, K (P ∘ e) *
        ENNReal.ofReal (scatteringTrialDeletedFactor f P (Finset.univ.image e) ^ 2) := by
  intro P ι
  let e := (Fintype.equivFin ι).symm
  let E := Equiv.embeddingCongr (Equiv.refl (Fin r)) e
  unfold scatteringTrialDeletedFactorObservable
  apply Fintype.sum_equiv E
  intro j
  have hE : (E j : Fin r → ι) = e ∘ j := rfl
  have hDel := deletedFactor_comp_equiv (ι := ScatteringTrialParticleLabel Sigma.fst x)
    hf P e (Finset.univ.image j)
  simp only [Finset.image_image] at hDel
  change K ((P ∘ e) ∘ j) * ENNReal.ofReal (scatteringTrialDeletedFactor f (P ∘ e) (Finset.univ.image j) ^ 2) = _
  rw [hE, Function.comp_assoc]
  have hImage :
      @Finset.image _ (ScatteringTrialParticleLabel Sigma.fst x)
        (fun a b ↦ LinearOrder.toDecidableEq a b) (e ∘ j) Finset.univ =
      @Finset.image _ (ScatteringTrialParticleLabel Sigma.fst x)
        (fun a b ↦ Sigma.instDecidableEqSigma a b) (e ∘ j) Finset.univ := by
    ext i
    simp only [Finset.mem_image]
  rw [hImage] at hDel
  exact congrArg (fun t : ℝ ↦ K (P ∘ e ∘ j) * ENNReal.ofReal (t ^ 2)) hDel

private theorem flattenScatteringTrialLists_factorial {E : Type*} [MeasurableSpace E]
    (r : ℕ) (K : (Fin r → E) → ℝ≥0∞)
    {n : ℕ} (x : Fin n → ScatteringTrialOrderedList E) :
    coherentPositionFactorialObservable r K (flattenScatteringTrialLists x) =
      ∑ e : Fin r ↪ ScatteringTrialParticleLabel Sigma.fst x,
        K (scatteringTrialParticlePosition Sigma.fst Sigma.snd x ∘ e) := by
  unfold coherentPositionFactorialObservable
  apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin r)) (Fintype.equivFin _).symm)
  intro j
  rfl

private theorem flattenScatteringTrialLists_factor {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} (hf : ∀ x, f (-x) = f x) {n : ℕ} (x : Fin n → ScatteringTrialOrderedList E) :
    let X := flattenScatteringTrialLists x
    scatteringTrialFactor f X.2 = scatteringTrialFactor f (scatteringTrialParticlePosition Sigma.fst Sigma.snd x) := by
  intro X
  simpa only [scatteringTrialFactor, Finset.image_empty] using
    (deletedFactor_comp_equiv hf (scatteringTrialParticlePosition Sigma.fst Sigma.snd x)
      (Fintype.equivFin _).symm ∅)
/-- For any ordered tuple test, the three scalar identifications with
the Poisson-list law suffice to transfer the deletion inequality to the
position law. These are the marked test, the squared Jastrow factor, and
the unweighted factorial test. -/
theorem scatteringTrialDeletedFactorObservable_le_of_poissonLists
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    (μ : Measure (CoherentPositionConfiguration E))
    (η : Measure (ScatteringTrialOrderedList E)) [IsProbabilityMeasure η] (rate : ℝ≥0)
    (r : ℕ) {K : (Fin r → E) → ℝ≥0∞} (hK : Measurable K) {f : E → ℝ}
    (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hEven : ∀ x, f (-x) = f x)
    (hMarked : (∫⁻ X, scatteringTrialDeletedFactorObservable r K f X ∂μ) =
      scatteringTrialPoissonListExpectation η rate (fun _ x ↦
        scatteringTrialDeletedFactorObservable r K f (flattenScatteringTrialLists x)))
    (hNorm : (∫⁻ X, ENNReal.ofReal (scatteringTrialFactor f X.2 ^ 2) ∂μ) =
      scatteringTrialPoissonListExpectation η rate (fun _ x ↦
        ENNReal.ofReal (scatteringTrialFactor f (flattenScatteringTrialLists x).2 ^ 2)))
    (hFree : (∫⁻ X, coherentPositionFactorialObservable r K X ∂μ) =
      scatteringTrialPoissonListExpectation η rate (fun _ x ↦
        coherentPositionFactorialObservable r K (flattenScatteringTrialLists x))) :
    (∫⁻ X, scatteringTrialDeletedFactorObservable r K f X ∂μ) ≤
      (∫⁻ X, ENNReal.ofReal (scatteringTrialFactor f X.2 ^ 2) ∂μ) *
        (∫⁻ X, coherentPositionFactorialObservable r K X ∂μ) := by
  rw [hMarked, hNorm, hFree]
  simp_rw [flattenScatteringTrialLists_mark r K hEven, flattenScatteringTrialLists_factor hEven,
    flattenScatteringTrialLists_factorial r K]
  exact scatteringTrialPoissonOrderedList_jastrow_le (I := Fin r) η rate hK hf hRange hEven
/-- Equality of the position and flattened Poisson-list laws on
measurable tests invariant under relabeling particles within each sector. -/
def scatteringTrialPositionLawMatchesPoissonLists
    {E : Type*} [MeasurableSpace E] (μ : Measure (CoherentPositionConfiguration E))
    (η : Measure (ScatteringTrialOrderedList E)) (rate : ℝ≥0) : Prop :=
  ∀ F : CoherentPositionConfiguration E → ℝ≥0∞, Measurable F →
    (∀ n (σ : Equiv.Perm (Fin n)) (X : Fin n → E), F ⟨n, X ∘ σ⟩ = F ⟨n, X⟩) →
    (∫⁻ X, F X ∂μ) = scatteringTrialPoissonListExpectation η rate (fun _ x ↦ F (flattenScatteringTrialLists x))

private theorem measurable_scatteringTrialDeletedFactor_section {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E] {f : E → ℝ} (hf : Measurable f)
    {n : ℕ} (S : Finset (Fin n)) :
    Measurable (fun X : Fin n → E ↦ scatteringTrialDeletedFactor f X S) := by
  unfold scatteringTrialDeletedFactor
  exact Finset.measurable_prod _ (fun p _ ↦ hf.comp ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)))

/-- The invariant-test identification suffices for deletion at every
tuple arity, including the physical two- and three-particle tests. -/
theorem scatteringTrialDeletedFactorObservable_le_of_invariantLaw
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    {μ : Measure (CoherentPositionConfiguration E)}
    {η : Measure (ScatteringTrialOrderedList E)} [IsProbabilityMeasure η] {rate : ℝ≥0}
    (hLaw : scatteringTrialPositionLawMatchesPoissonLists μ η rate)
    (r : ℕ) {K : (Fin r → E) → ℝ≥0∞} (hK : Measurable K) {f : E → ℝ}
    (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hEven : ∀ x, f (-x) = f x) :
    (∫⁻ X, scatteringTrialDeletedFactorObservable r K f X ∂μ) ≤
      (∫⁻ X, ENNReal.ofReal (scatteringTrialFactor f X.2 ^ 2) ∂μ) *
        (∫⁻ X, coherentPositionFactorialObservable r K X ∂μ) := by
  refine scatteringTrialDeletedFactorObservable_le_of_poissonLists μ η rate r hK hf hRange hEven
    (hLaw _ ?_ ?_) (hLaw _ ?_ ?_) (hLaw _ (measurable_coherentPositionFactorialObservable r hK) ?_)
  · apply measurable_coherentPosition_of_sectors
    intro n
    change Measurable (fun X : Fin n → E ↦ ∑ e : Fin r ↪ Fin n, K (X ∘ e) *
      ENNReal.ofReal (scatteringTrialDeletedFactor f X (Finset.univ.image e) ^ 2))
    exact Finset.measurable_fun_sum _ (fun e _ ↦
      (hK.comp (measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (e i)))).mul
        ((measurable_scatteringTrialDeletedFactor_section hf (Finset.univ.image e)).pow_const 2).ennreal_ofReal)
  · intro n σ X
    unfold scatteringTrialDeletedFactorObservable
    let E := Equiv.embeddingCongr (Equiv.refl (Fin r)) σ
    apply Fintype.sum_equiv E
    intro j
    have hE : (E j : Fin r → Fin n) = σ ∘ j := rfl
    rw [hE, Function.comp_assoc]
    apply congrArg (fun t : ℝ ↦ K (X ∘ σ ∘ j) * ENNReal.ofReal (t ^ 2))
    simpa only [Finset.image_image] using deletedFactor_comp_equiv hEven X σ (Finset.univ.image j)
  · exact measurable_coherentPosition_of_sectors (fun n ↦ by
      change Measurable (fun X : Fin n → E ↦ ENNReal.ofReal (scatteringTrialDeletedFactor f X ∅ ^ 2))
      exact ((measurable_scatteringTrialDeletedFactor_section hf ∅).pow_const 2).ennreal_ofReal)
  · intro n σ X
    exact congrArg (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2))
      (by simpa only [scatteringTrialFactor, Finset.image_empty] using deletedFactor_comp_equiv hEven X σ ∅)
  · intro n σ X
    unfold coherentPositionFactorialObservable
    apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin r)) σ)
    intro j
    rfl
private theorem ScatteringTrialProfile.lintegral_factor_sq_eq_ofReal_integral
    {L : SideLength} (f : ScatteringTrialProfile L) (μ : Measure (CoherentPositionConfiguration (Torus L)))
    [IsProbabilityMeasure μ] :
    (∫⁻ X, ENNReal.ofReal (f.factor X.1 X.2 ^ 2) ∂μ) =
      ENNReal.ofReal (∫ X, f.factor X.1 X.2 ^ 2 ∂μ) := by
  let F (X : CoherentPositionConfiguration (Torus L)) := f.factor X.1 X.2 ^ 2
  have hMeas : Measurable F := measurable_coherentPosition_of_sectors (fun n ↦ (f.measurable_factor n).pow_const 2)
  have hInt : Integrable F μ := (integrable_const 1).mono' hMeas.aestronglyMeasurable
    (Eventually.of_forall fun X ↦ by
      rw [show F X = f.factor X.1 X.2 ^ 2 from rfl, Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [one_pow] using pow_le_pow_left₀ (f.factor_mem_Icc X.1 X.2).1 (f.factor_mem_Icc X.1 X.2).2 2)
  exact (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

/-- The triple deletion estimate in the physical Weyl convention follows
from the Poisson-list identification for invariant position tests. -/
theorem ScatteringTrialProfile.weyl_markedTriple_deletion_of_invariantLaw {L : SideLength}
    (f : ScatteringTrialProfile L) {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {η : Measure (ScatteringTrialOrderedList (Torus L))} [IsProbabilityMeasure η] {rate : ℝ≥0}
    (hLaw : scatteringTrialPositionLawMatchesPoissonLists (weylDisplacedThermalPosition L hβ hm D) η rate) :
    let μ := weylDisplacedThermalPosition L hβ hm D
    let Z := ∫ X, f.factor X.1 X.2 ^ 2 ∂μ
    (∫⁻ X, ENNReal.ofReal (f.markedTripleCost X.1 X.2) ∂μ) ≤ ENNReal.ofReal Z *
      (∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X ∂μ) := by
  intro μ Z
  have h := scatteringTrialDeletedFactorObservable_le_of_invariantLaw hLaw 3
    f.measurable_markedTripleKernel f.measurable_value f.range f.even
  have hZ : (∫⁻ X, ENNReal.ofReal (scatteringTrialFactor f.value X.2 ^ 2) ∂μ) = ENNReal.ofReal Z :=
    f.lintegral_factor_sq_eq_ofReal_integral μ
  rw [hZ] at h
  simp_rw [f.markedTripleCost_eq_embeddingSum]
  exact h

/-- The same Poisson-list identification supplies the physical pair
deletion bound with the ordered-embedding normalization. -/
theorem ScatteringTrialProfile.weyl_markedPair_deletion_of_invariantLaw {L : SideLength}
    (f : ScatteringTrialProfile L) (v : Interaction) {c β m D : ℝ} (hc : 0 ≤ c)
    (hβ : 0 < β) (hm : 0 < m)
    {η : Measure (ScatteringTrialOrderedList (Torus L))} [IsProbabilityMeasure η] {rate : ℝ≥0}
    (hLaw : scatteringTrialPositionLawMatchesPoissonLists (weylDisplacedThermalPosition L hβ hm D) η rate) :
    let μ := weylDisplacedThermalPosition L hβ hm D
    let Z := ∫ X, f.factor X.1 X.2 ^ 2 ∂μ
    (∫⁻ X, ENNReal.ofReal (f.markedPairCost v c X.1 X.2) ∂μ) ≤ ENNReal.ofReal Z *
      (∫⁻ X, coherentPositionFactorialObservable 2 (f.markedPairKernel v c) X ∂μ) := by
  intro μ Z
  have h := scatteringTrialDeletedFactorObservable_le_of_invariantLaw hLaw 2
    (f.measurable_markedPairKernel v c) f.measurable_value f.range f.even
  have hZ : (∫⁻ X, ENNReal.ofReal (scatteringTrialFactor f.value X.2 ^ 2) ∂μ) = ENNReal.ofReal Z :=
    f.lintegral_factor_sq_eq_ofReal_integral μ
  rw [hZ] at h
  simp_rw [f.markedPairCost_eq_embeddingSum v hc]
  exact h
/-- The normalized triple cross term for the actual physical Weyl
position law has order four in the scattering length, provided the
marked-deletion inequality and the quadratic gradient mass bound. -/
theorem ScatteringTrialProfile.weyl_markedTriple_le_quartic {L : SideLength}
    (f : ScatteringTrialProfile L) {β m D B A u : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    (hB : massiveIdealBoxDensity L β m ≤ B)
    (hA : 0 ≤ A)
    (hGrad : (∫⁻ x, ENNReal.ofReal (f.pairGradient x)) ≤ ENNReal.ofReal (A * u ^ 2)) :
    let μ := weylDisplacedThermalPosition L hβ hm D
    let Z := ∫ X, f.factor X.1 X.2 ^ 2 ∂μ
    let F := ∫⁻ X, coherentPositionFactorialObservable 3 f.markedTripleKernel X ∂μ
    (∫⁻ X, ENNReal.ofReal (f.markedTripleCost X.1 X.2) ∂μ) ≤ ENNReal.ofReal Z * F →
    (∫⁻ X, ENNReal.ofReal (f.markedTripleCost X.1 X.2) ∂μ) ≤
      ENNReal.ofReal (Z * (L.val ^ 3 * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2) * u ^ 4)) := by
  intro μ Z F hDelete
  have hB' := (scatteringTrialMassiveThermalDensity_nonneg L hβ hm).trans hB
  exact f.markedTriple_le_quartic μ (by positivity) hA hGrad hDelete
    (f.weyl_factorialTriple_le hβ hm hD hB)

private theorem pairGradient_integrable_of_bound {L : SideLength} (f : ScatteringTrialProfile L)
    {C : ℝ} (hC : ∀ x, f.pairGradient x ≤ C) : Integrable f.pairGradient := by
  let : IsFiniteMeasure (volume : Measure (Torus L)) := ⟨by
    rw [torus_volume_univ]
    exact ENNReal.ofReal_lt_top⟩
  refine (integrable_const C).mono' f.measurable_pairGradient.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hx : 0 ≤ f.pairGradient x := norm_nonneg _
  rw [Real.norm_of_nonneg hx]
  exact hC x

/-- Hard-sphere smooth profiles with a fixed cutoff have the quadratic
gradient mass required for the quartic cross-term estimate. -/
theorem eventually_hardSphereScatteringTrialApprox_gradientMass_le
    (L : SideLength) {u lam D₁ : ℝ} (hu : 0 < u) (hlam : 0 < lam) (hlamD₁ : lam < D₁)
    (hFits : D₁ * u < L.val / 2) :
    let ha := mul_pos hlam hu
    let haR := mul_lt_mul_of_pos_right hlamD₁ hu
    let f := hardSphereScatteringTrialApproxProfile L ha haR hFits
    ∀ᶠ k in atTop, (∫⁻ x, ENNReal.ofReal ((f k).pairGradient x)) ≤
      ENNReal.ofReal ((4 * Real.pi * lam * D₁ + 1) * u ^ 2) := by
  intro ha haR f
  have hT := (tendsto_hardSphereScatteringTrialApprox_costs L ha haR hFits).2
  have hLt : 4 * Real.pi * (lam * u * (D₁ * u)) < (4 * Real.pi * lam * D₁ + 1) * u ^ 2 := by
    ring_nf
    linarith [sq_pos_of_pos hu]
  filter_upwards [hT.eventually (Iio_mem_nhds hLt),
    eventually_hardSphereTrialApprox_periodicGradient_bound L ha haR hFits] with k hk hBound
  have hInt := pairGradient_integrable_of_bound (f k) (fun x ↦ (le_abs_self _).trans (hBound x))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hk.le

/-- Bounded-repulsion smooth profiles have the same quadratic order of
gradient mass when the cutoff radius is proportional to the scattering length. -/
theorem eventually_boundedScatteringTrialApprox_gradientMass_le
    (L : SideLength) (w : BoundedRepulsion) {C u D₁ : ℝ} (hu : 0 < u)
    (hV : ∀ t, w.radialValue t ∈ Icc (0 : ℝ) C) (hwR : w.range ≤ D₁ * u)
    (hFits : D₁ * u < L.val / 2) :
    let hR := w.range_pos.trans_le hwR
    let f := boundedScatteringTrialApproxProfile L w.measurable_radialValue hV hR hFits
    ∀ᶠ k in atTop, (∫⁻ x, ENNReal.ofReal ((f k).pairGradient x)) ≤
      ENNReal.ofReal ((4 * Real.pi * D₁ ^ 2 + 1) * u ^ 2) := by
  intro hR f
  let g := scatteringTrialPeriodicGradient L (boundedScatteringRadialCutoff w.radialValue (D₁ * u))
  have hT := (tendsto_boundedScatteringTrialApprox_costs L w hV hwR hFits).2
  have hG := (boundedScatteringTrial_periodicMasses L w hwR hFits).2
  change (∫⁻ x, ENNReal.ofReal (g x)) ≤ _ at hG
  have hAE := ae_boundedScatteringTrial_periodicGradient L w.measurable_radialValue hV w.range_pos hwR hFits
  have hMeas : AEStronglyMeasurable g (volume : Measure (Torus L)) :=
    ((measurable_scatteringTrialPeriodicPair L (measurable_scatteringTrialRadialGradient 0
      (D₁ * u) (boundedScatteringRadialInterior w.radialValue (D₁ * u)))).aestronglyMeasurable).congr (hAE.mono (fun _ hx ↦ hx.symm))
  have hGInt : (∫ x, g x) ≤ 4 * Real.pi * (D₁ * u) ^ 2 := by
    have hG₀ : 0 ≤ᵐ[(volume : Measure (Torus L))] g := Eventually.of_forall fun _ ↦ norm_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hG₀ hMeas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hLt : (∫ x, g x) < (4 * Real.pi * D₁ ^ 2 + 1) * u ^ 2 := hGInt.trans_lt (by
    ring_nf
    linarith [sq_pos_of_pos hu])
  obtain ⟨A, _, hBound⟩ := exists_boundedScatteringTrialRadialApprox_deriv_bound w.measurable_radialValue hV hR
  filter_upwards [hT.eventually (Iio_mem_nhds hLt)] with k hk
  have hInt := pairGradient_integrable_of_bound (f k) (fun x ↦ by
    change scatteringTrialPeriodicGradient L (boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR k) x ≤ A
    rw [boundedScatteringTrialApprox_periodicGradient L w.measurable_radialValue hV hR hFits]
    exact (le_abs_self _).trans (hBound k _))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hk.le
end
end BoseEinstein
