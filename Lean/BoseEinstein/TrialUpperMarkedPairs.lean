import BoseEinstein.ScatteringTrialWeylMarkedTuples
import BoseEinstein.ScatteringTrialFullGaussianPosition
import BoseEinstein.ScatteringTrialKineticAssemblyFactorial
import BoseEinstein.CircularGaussianQuartic
import BoseEinstein.ScatteringTrialFiniteGaussianRadial
import BoseEinstein.ScatteringTrialPhysicalCosts
import BoseEinstein.OpenCycleMagnitude
import BoseEinstein.RescaledIdealHeatSeries

/-!
# The normalized ordered-pair contribution to the sharp upper trial
-/

namespace BoseEinstein

open Filter MeasureTheory Measure Set ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal Topology
open private tendsto_weylTruncatedPosition_apply from BoseEinstein.ScatteringTrialFullGaussianPosition
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition
open private norm_planeWave from BoseEinstein.OpenCycleMagnitude
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition
open private hardSphereScatteringTrial_radialMasses boundedScatteringTrial_radialData
  from BoseEinstein.ScatteringTrialPhysicalCosts

noncomputable section

private instance (L : SideLength) : IsNegInvariant (volume : Measure (Torus L)) where
  neg_eq_self := (measurePreserving_pi
    (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
    (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
    (fun _ ↦ measurePreserving_neg (volume : Measure (AddCircle L.val)))).map_eq

private theorem lintegral_intensity_product_le {A B : Type*}
    [MeasurableSpace A] (ρ : Measure A) {φ : A → B → ℂ} (x y : B)
    (hφ : ∀ x, Measurable (fun a ↦ φ a x)) {C : ℝ≥0∞}
    (hC : ∀ x, (∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 4) ∂ρ) ≤ C) :
    (∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 2) * ENNReal.ofReal (‖φ a y‖ ^ 2) ∂ρ) ≤ C := by
  let F (x : B) (a : A) := ENNReal.ofReal (‖φ a x‖ ^ 4)
  have hF (x : B) : Measurable (F x) := ((hφ x).norm.pow_const 4).ennreal_ofReal
  have h : ∀ a, ENNReal.ofReal (‖φ a x‖ ^ 2) * ENNReal.ofReal (‖φ a y‖ ^ 2) ≤
      (2 : ℝ≥0∞)⁻¹ * (F x a + F y a) := by
    intro a
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖φ a x‖ ^ 2 - ‖φ a y‖ ^ 2)])
  calc
    _ ≤ ∫⁻ a, (2 : ℝ≥0∞)⁻¹ * (F x a + F y a) ∂ρ := lintegral_mono h
    _ = (2 : ℝ≥0∞)⁻¹ * ((∫⁻ a, F x a ∂ρ) + ∫⁻ a, F y a ∂ρ) := by
      have hSum : Measurable (fun a ↦ F x a + F y a) := (hF x).add (hF y)
      rw [lintegral_const_mul _ hSum, lintegral_add_left (hF x)]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (C + C) := mul_le_mul_right (add_le_add (hC x) (hC y)) _
    _ = C := by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- A one-point fourth-moment bound controls the ordered-pair displacement
test in a coherent mixture by one volume times the displacement mass. -/
theorem coherentPositionMixture_pair_displacement_le {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [SigmaFinite ρ] (L : SideLength) {φ : A → Torus L → ℂ}
    (hφ : Measurable (fun p : A × Torus L ↦ φ p.1 p.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2))
    {C : ℝ≥0∞} (hC : ∀ x, (∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 4) ∂ρ) ≤ C)
    {K : Torus L → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ X, coherentPositionFactorialObservable 2 (fun x ↦ K (x 0 - x 1)) X
      ∂coherentPositionMixture ρ volume φ) ≤
      ENNReal.ofReal (L.val ^ 3) * C * (∫⁻ x, K x) := by
  let V : Measure (Torus L) := volume
  let : IsFiniteMeasure V := ⟨by rw [show V univ = _ from torus_volume_univ L]; exact ENNReal.ofReal_lt_top⟩
  let r (x y : Torus L) := ∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 2) * ENNReal.ofReal (‖φ a y‖ ^ 2) ∂ρ
  let F (p : Torus L × Torus L) := r p.1 p.2 * K (p.1 - p.2)
  let E := MeasurableEquiv.piFinTwo (fun _ ↦ Torus L)
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin 2 ↦ V)) (V.prod V) :=
    measurePreserving_piFinTwo _
  have hR : Measurable (fun p : Torus L × Torus L ↦ r p.1 p.2) := by
    have h : Measurable (fun q : (Torus L × Torus L) × A ↦
        ENNReal.ofReal (‖φ q.2 q.1.1‖ ^ 2) * ENNReal.ofReal (‖φ q.2 q.1.2‖ ^ 2)) :=
      (((hφ.comp (measurable_snd.prodMk (measurable_fst.fst))).norm.pow_const 2).ennreal_ofReal).mul
        (((hφ.comp (measurable_snd.prodMk (measurable_fst.snd))).norm.pow_const 2).ennreal_ofReal)
    exact h.lintegral_prod_right'
  have hF : Measurable F := hR.mul (hK.comp (measurable_fst.sub measurable_snd))
  have hKernel : Measurable (fun x : Fin 2 → Torus L ↦ K (x 0 - x 1)) :=
    hK.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  rw [coherentPositionMixture_factorial_density ρ V hφ hφ₂ 2 hKernel]
  simp only [Fin.prod_univ_two]
  change (∫⁻ x, F (E x) ∂Measure.pi (fun _ : Fin 2 ↦ V)) ≤ _
  rw [← hE.lintegral_map_equiv F E, lintegral_prod _ hF.aemeasurable]
  rw [← torus_volume_univ L]
  exact scatteringTrial_lintegral_pairFactorial_le V
    (fun x y ↦ lintegral_intensity_product_le ρ x y
      (fun z ↦ hφ.comp (measurable_id.prodMk measurable_const)) hC) hK

private theorem lintegral_le_of_eventually_setwise_bound {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} [l.NeBot] {μ : Measure Ω} {ν : ι → Measure Ω}
    (hν : ∀ s, MeasurableSet s → Tendsto (fun i ↦ ν i s) l (𝓝 (μ s)))
    {F : Ω → ℝ≥0∞} {C : ℝ≥0∞} (hC : ∀ᶠ i in l, (∫⁻ x, F x ∂ν i) ≤ C) :
    (∫⁻ x, F x ∂μ) ≤ C := by
  rw [lintegral_eq_nnreal]
  refine iSup_le (fun f ↦ iSup_le (fun hf ↦ ?_))
  let g := f.map ((↑) : ℝ≥0 → ℝ≥0∞)
  have h (c : ℝ≥0∞) (hc : c ∈ g.range) :
      Tendsto (fun i ↦ c * ν i (g ⁻¹' {c})) l (𝓝 (c * μ (g ⁻¹' {c}))) := by
    obtain ⟨a, rfl⟩ := SimpleFunc.mem_range.mp hc
    exact ENNReal.Tendsto.const_mul (hν _ (g.measurable (MeasurableSet.singleton _)))
      (Or.inr ENNReal.coe_ne_top)
  have hInt : Tendsto (fun i ↦ g.lintegral (ν i)) l (𝓝 (g.lintegral μ)) := by
    simp only [SimpleFunc.lintegral]
    exact tendsto_finsetSum _ h
  refine le_of_tendsto hInt (hC.mono (fun i hi ↦ ?_))
  exact ((SimpleFunc.lintegral_eq_lintegral g (ν i)).ge.trans (lintegral_mono hf)).trans hi

/-- A uniform pair estimate in the finite-mode Cox laws passes to the
actual full Weyl position law, even for unbounded nonnegative tests. -/
theorem weylDisplacedThermalPosition_pair_le_of_truncated (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) {K : Torus L → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ A : Finset Mode, (0 : Mode) ∈ A →
      (∫⁻ X, coherentPositionFactorialObservable 2 (fun x ↦ K (x 0 - x 1)) X
        ∂weylDisplacedThermalTruncatedPosition L hβ hm D A) ≤ C) :
    (∫⁻ X, coherentPositionFactorialObservable 2 (fun x ↦ K (x 0 - x 1)) X
      ∂weylDisplacedThermalPosition L hβ hm D) ≤ C := by
  refine lintegral_le_of_eventually_setwise_bound (l := atTop)
    (fun _ hs ↦ tendsto_weylTruncatedPosition_apply L hβ hm D hs) ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Mode)] with A hA
  exact hC A (hA (Finset.mem_singleton_self 0))

private theorem vacuumHusimi_eq_circularGaussian :
    numberStateHusimiMeasure 0 = circularGaussian 1 := by
  let E := Complex.measurableEquivRealProd
  let v : ℝ≥0 := 1 / 2
  let g := gaussianPDF 0 v
  have hv : v ≠ 0 := by norm_num [v]
  have hg : Measurable g := measurable_gaussianPDF _ _
  change volume.withDensity (fun z ↦ ENNReal.ofReal (numberStateHusimiDensity 0 z)) =
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map E.symm
  rw [gaussianReal_of_var_ne_zero 0 hv, prod_withDensity hg hg]
  have hDensity (z : ℂ) :
      ENNReal.ofReal (numberStateHusimiDensity 0 z) = g (E z).1 * g (E z).2 := by
    dsimp only [g, E, Complex.measurableEquivRealProd_apply]
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [gaussianPDFReal_def]
    norm_num [v, numberStateHusimiDensity, gaussianPDFReal, div_eq_mul_inv]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hNorm : Real.sqrt 2 * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹) =
        (Real.sqrt Real.pi)⁻¹ := by
      rw [mul_left_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne', mul_one]
    have hConst : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = Real.pi⁻¹ := by
      rw [← pow_two, inv_pow, Real.sq_sqrt Real.pi_pos.le]
    rw [hNorm, mul_mul_mul_comm, hConst, ← Real.exp_add]
    ring_nf
  ext s hs
  rw [Measure.map_apply E.symm.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (E.symm.measurable hs), ← lintegral_indicator hs,
    ← lintegral_indicator (E.symm.measurable hs)]
  let G (p : ℝ × ℝ) := (E.symm ⁻¹' s).indicator (fun a ↦ g a.1 * g a.2) p
  change _ = ∫⁻ p, G p ∂(volume : Measure (ℝ × ℝ))
  rw [Complex.volume_preserving_equiv_real_prod.lintegral_map_equiv G E]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ s
  · simpa [G, hz] using hDensity z
  · simp [G, hz]

private theorem circularGaussian_exp_mul_re (b : ℝ≥0) (c : ℂ) :
    (∫ z, Complex.exp (↑((z * c).re) * Complex.I) ∂circularGaussian b) =
      Complex.exp ((-(b : ℝ) * ‖c‖ ^ 2 / 4 : ℝ) : ℂ) := by
  let v : ℝ≥0 := b / 2
  let μ := gaussianReal 0 v
  let F (t x : ℝ) : ℂ := Complex.exp (↑(x * t) * Complex.I)
  have hFun (p : ℝ × ℝ) :
      Complex.exp (↑((Complex.equivRealProdCLM.symm p * c).re) * Complex.I) =
        F c.re p.1 * F (-c.im) p.2 := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.mul_re]
    change (↑(p.1 * c.re - p.2 * c.im) : ℂ) * Complex.I =
      (↑(p.1 * c.re) : ℂ) * Complex.I + (↑(p.2 * -c.im) : ℂ) * Complex.I
    push_cast
    ring
  have hF (t : ℝ) : (∫ x, F t x ∂μ) = Complex.exp ((-(v : ℝ) * t ^ 2 / 2 : ℝ) : ℂ) := by
    calc
      _ = charFun μ t := by simp [charFun_apply_real, F, mul_comm (↑t : ℂ)]
      _ = _ := by rw [charFun_gaussianReal]; push_cast; ring_nf
  rw [circularGaussian, integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable
    (by fun_prop)]
  change (∫ p, Complex.exp (↑((Complex.equivRealProdCLM.symm p * c).re) * Complex.I) ∂μ.prod μ) = _
  simp_rw [hFun]
  rw [integral_prod_mul (F c.re) (F (-c.im)), hF, hF, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_add]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [v, NNReal.coe_div, NNReal.coe_ofNat]
  ring

private theorem charFun_circularGaussian (b : ℝ≥0) (t : ℂ) :
    charFun (circularGaussian b) t = Complex.exp ((-(b : ℝ) * ‖t‖ ^ 2 / 4 : ℝ) : ℂ) := by
  unfold charFun
  have h (z : ℂ) : inner ℝ z t = (z * conj t).re := by rw [real_inner_comm, Complex.inner]
  simp_rw [h]
  simpa only [Complex.norm_conj] using circularGaussian_exp_mul_re b (conj t)

private theorem map_scatteringStandardGaussian_sum_mul {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    (scatteringStandardGaussian ι).map (fun z ↦ ∑ i, z i * a i) =
      circularGaussian (∑ i, NNReal.mk (‖a i‖ ^ 2) (sq_nonneg _)) := by
  let F (z : ι → ℂ) := ∑ i, z i * a i
  let μ := scatteringStandardGaussian ι
  have hF : Measurable F := by unfold F; fun_prop
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi
    (fun _ : ι ↦ numberStateHusimiMeasure 0)))
  let : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  change μ.map F = _
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_circularGaussian, charFun, integral_map hF.aemeasurable (by fun_prop)]
  have h (z : ι → ℂ) : Complex.exp (↑(inner ℝ (F z) t) * Complex.I) =
      ∏ i, Complex.exp (↑((z i * (a i * conj t)).re) * Complex.I) := by
    rw [real_inner_comm, Complex.inner, ← Complex.exp_sum]
    simp only [F, Finset.sum_mul, Complex.re_sum, Complex.ofReal_sum, mul_assoc]
  simp_rw [h]
  change (∫ z, ∏ i, Complex.exp (↑((z i * (a i * conj t)).re) * Complex.I)
    ∂Measure.pi (fun _ : ι ↦ numberStateHusimiMeasure 0)) = _
  rw [integral_fintype_prod_eq_prod
    (fun i (z : ℂ) ↦ Complex.exp (↑((z * (a i * conj t)).re) * Complex.I))]
  simp_rw [vacuumHusimi_eq_circularGaussian, circularGaussian_exp_mul_re, norm_mul,
    Complex.norm_conj, ← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  rw [NNReal.coe_sum, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_pow]

/-- At any fixed position, a finite Fourier field is circular Gaussian
with variance equal to the retained coherent occupation per unit volume. -/
theorem map_scatteringFiniteModeAmplitude (L : SideLength) (A : Finset Mode)
    (q : A → ℝ) (hq : ∀ k, 0 ≤ q k) (hq₁ : ∀ k, q k < 1) (x : Torus L) :
    (scatteringFiniteModeCoherentLaw q).map (fun z ↦ scatteringFiniteModeAmplitude L A z x) =
      circularGaussian (Real.toNNReal ((∑ k : A, q k / (1 - q k)) / L.val ^ 3)) := by
  let a (k : A) := (Real.sqrt (q k / (1 - q k)) : ℂ) * planeWave L k.val x
  let F (z : A → ℂ) := scatteringFiniteModeAmplitude L A z x
  have hS : Measurable (fun (z : A → ℂ) k ↦ Real.sqrt (q k / (1 - q k)) • z k) := by fun_prop
  have hF : Measurable F := (continuous_scatteringFiniteModeAmplitude L A).measurable.comp
    (measurable_id.prodMk measurable_const)
  change (scatteringFiniteModeCoherentLaw q).map F = _
  rw [scatteringFiniteModeCoherentLaw_eq_map_standard, Measure.map_map hF hS]
  have hComp : F ∘ (fun (z : A → ℂ) k ↦ Real.sqrt (q k / (1 - q k)) • z k) =
      fun z ↦ ∑ k, z k * a k := by
    funext z
    unfold F scatteringFiniteModeAmplitude Function.comp
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp only [Complex.real_smul, a]
    ring
  rw [hComp, map_scatteringStandardGaussian_sum_mul]
  congr 1
  apply NNReal.eq
  have hq₀ (k : A) : 0 ≤ q k / (1 - q k) := div_nonneg (hq k) (sub_pos.2 (hq₁ k)).le
  rw [NNReal.coe_sum, Real.coe_toNNReal _ (div_nonneg (Finset.sum_nonneg (fun k _ ↦ hq₀ k))
    (pow_nonneg L.property.le _)), Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  change ‖a k‖ ^ 2 = _
  dsimp only [a]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_planeWave,
    mul_pow, Real.sq_sqrt (hq₀ k), inv_pow, Real.sq_sqrt (pow_nonneg L.property.le _)]
  exact (div_eq_mul_inv _ _).symm

private theorem massiveIdealModeWeight_coherentVariance_eq (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (k : Mode) :
    massiveIdealModeWeight L β m k / (1 - massiveIdealModeWeight L β m k) =
      boseOccupation (idealModeGap L β m k) := by
  have h := idealGeometricSuccess_mean (idealModeGap_nonneg L hβ.le hm.le k)
  change (1 - (1 - Real.exp (-idealModeGap L β m k))) /
    (1 - Real.exp (-idealModeGap L β m k)) = _ at h
  rwa [sub_sub_cancel] at h

private theorem massiveIdealBoxDensity_eq_coherentVariance (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    massiveIdealBoxDensity L β m =
      (∑' k, massiveIdealModeWeight L β m k / (1 - massiveIdealModeWeight L β m k)) / L.val ^ 3 := by
  unfold massiveIdealBoxDensity
  simp_rw [massiveIdealModeWeight_coherentVariance_eq L hβ hm]

theorem scatteringTrialMassiveThermalDensity_nonneg (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) : 0 ≤ massiveIdealBoxDensity L β m := by
  rw [massiveIdealBoxDensity_eq_coherentVariance L hβ hm]
  exact div_nonneg (tsum_nonneg (fun k ↦
    div_nonneg (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).1.le
      (sub_pos.2 (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).2).le)) (pow_nonneg L.property.le _)

/-- Ordered pair tests of the full Weyl position law obey the sharp
quartic cap of the displaced massive thermal density. -/
theorem weylDisplacedThermalPosition_pair_displacement_le (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {K : Torus L → ℝ≥0∞} (hK : Measurable K) :
    let b := massiveIdealBoxDensity L β m
    (∫⁻ X, coherentPositionFactorialObservable 2 (fun x ↦ K (x 0 - x 1)) X
      ∂weylDisplacedThermalPosition L hβ hm D) ≤
      ENNReal.ofReal (L.val ^ 3) * ENNReal.ofReal (localScatteringPolynomial b (D + b)) *
      (∫⁻ x, K x) := by
  intro b
  apply weylDisplacedThermalPosition_pair_le_of_truncated L hβ hm
  intro A hA
  let q (k : Mode) := massiveIdealModeWeight L β m k
  let ρ := scatteringFiniteModeCoherentLaw (fun k : A ↦ q k.val)
  let φ (z : A → ℂ) (x : Torus L) := (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x
  let bA := (∑ k : A, q k.val / (1 - q k.val)) / L.val ^ 3
  have hq₀ (k : Mode) : 0 ≤ q k := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).1.le
  have hq₁ (k : Mode) : q k < 1 := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).2
  have hnonneg (k : Mode) : 0 ≤ q k / (1 - q k) := div_nonneg (hq₀ k) (sub_pos.2 (hq₁ k)).le
  have hbA : 0 ≤ bA := div_nonneg (Finset.sum_nonneg (fun k _ ↦ hnonneg k.val)) (pow_nonneg L.property.le _)
  have hbb : bA ≤ b := by
    dsimp only [bA, b]
    rw [massiveIdealBoxDensity_eq_coherentVariance L hβ hm]
    apply div_le_div_of_nonneg_right _ (pow_nonneg L.property.le _)
    rw [Finset.sum_coe_sort A (fun k ↦ q k / (1 - q k))]
    exact (summable_massiveIdealCoherentVariance L hβ hm).sum_le_tsum A (fun k _ ↦ hnonneg k)
  have hφC : Continuous (fun p : (A → ℂ) × Torus L ↦ φ p.1 p.2) :=
    continuous_const.add (continuous_scatteringFiniteModeAmplitude L A)
  let : IsFiniteMeasure (volume : Measure (Torus L)) :=
    ⟨by rw [torus_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  have hφ₂ (z : A → ℂ) : Integrable (fun x ↦ ‖φ z x‖ ^ 2) := by
    have h := hφC.comp (continuous_const.prodMk continuous_id :
      Continuous (fun x : Torus L ↦ (z, x)))
    exact (h.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [weylDisplacedThermalTruncatedPosition_eq_cox L A hA hβ hm hD,
    ← coherentPositionMixture_eq ρ volume hφC.measurable hφ₂]
  apply coherentPositionMixture_pair_displacement_le ρ L hφC.measurable hφ₂ _ hK
  intro x
  let H (z : ℂ) := ENNReal.ofReal (‖(Real.sqrt D : ℂ) + z‖ ^ 4)
  have hHM : Measurable H := by unfold H; fun_prop
  have hFM : Measurable (fun z ↦ scatteringFiniteModeAmplitude L A z x) :=
    (continuous_scatteringFiniteModeAmplitude L A).measurable.comp
      (measurable_id.prodMk measurable_const)
  change (∫⁻ z, H (scatteringFiniteModeAmplitude L A z x) ∂ρ) ≤ _
  rw [← lintegral_map hHM hFM, map_scatteringFiniteModeAmplitude L A
    (fun k : A ↦ q k.val) (fun k ↦ hq₀ k.val) (fun k ↦ hq₁ k.val)]
  have hMom := circularGaussian_shift_fourth bA.toNNReal (Real.sqrt D : ℂ)
  change (∫⁻ z, H z ∂circularGaussian bA.toNNReal) ≤ _
  dsimp only [H]
  rw [← ofReal_integral_eq_lintegral_ofReal hMom.1 (Eventually.of_forall fun _ ↦ by positivity),
    hMom.2, Real.coe_toNNReal _ hbA, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show Real.sqrt D ^ 4 = D ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hD],
    Real.sq_sqrt hD]
  apply ENNReal.ofReal_le_ofReal
  calc
    D ^ 2 + 4 * bA * D + 2 * bA ^ 2 ≤ D ^ 2 + 4 * b * D + 2 * b ^ 2 := by gcongr
    _ = localScatteringPolynomial b (D + b) := by unfold localScatteringPolynomial; ring

variable {L : SideLength} {β m D : ℝ}

/-- The sharp quartic pair cap with the exact hard-sphere scattering
coefficient for the truncated radial profile. -/
theorem weylDisplacedThermalPosition_hardSphere_pair_le
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) {a R : ℝ}
    (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    let g := scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)
    let K (x : Torus L) := ENNReal.ofReal
      (scatteringTrialPeriodicPair L (fun r ↦ rescaledKineticCoefficient * g r ^ 2) x)
    let b := massiveIdealBoxDensity L β m
    (∫⁻ X, coherentPositionFactorialObservable 2 (fun x ↦ K (x 0 - x 1)) X
      ∂weylDisplacedThermalPosition L hβ hm D) ≤
      ENNReal.ofReal (L.val ^ 3) * ENNReal.ofReal (localScatteringPolynomial b (D + b)) *
        ENNReal.ofReal (a / (1 - a / R)) := by
  intro g K b
  have hg : Measurable g := measurable_scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)
  have hK : Measurable K := (measurable_scatteringTrialPeriodicPair L
    ((hg.pow_const 2).const_mul _)).ennreal_ofReal
  have hMass : (∫⁻ x, K x) = ENNReal.ofReal (a / (1 - a / R)) :=
    (hardSphereScatteringTrial_radialMasses L ha haR hR).1
  simpa only [hMass] using weylDisplacedThermalPosition_pair_displacement_le L hβ hm hD hK

/-- The sharp quartic pair cap with the exact scattering coefficient
for a bounded repulsion and its truncated radial profile. -/
theorem weylDisplacedThermalPosition_bounded_pair_le
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) (w : BoundedRepulsion) {R : ℝ}
    (hwR : w.range ≤ R) (hR : R < L.val / 2) :
    let f := scatteringTrialPeriodicPair L (boundedScatteringRadialCutoff w.radialValue R)
    let g := scatteringTrialPeriodicPair L
      (scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior w.radialValue R))
    let K (x : Torus L) := ENNReal.ofReal
      (rescaledKineticCoefficient * g x ^ 2 + w.periodize L x / 2 * f x ^ 2)
    let b := massiveIdealBoxDensity L β m
    let a := boundedRadialScatteringLength w.radialValue w.range
    (∫⁻ X, coherentPositionFactorialObservable 2 (fun x ↦ K (x 0 - x 1)) X
      ∂weylDisplacedThermalPosition L hβ hm D) ≤
      ENNReal.ofReal (L.val ^ 3) * ENNReal.ofReal (localScatteringPolynomial b (D + b)) *
        ENNReal.ofReal (a / (1 - a / R)) := by
  intro f g K b a
  obtain ⟨hK, _, hMass, _⟩ := boundedScatteringTrial_radialData L w hwR hR
  have hKm : Measurable K := hK.ennreal_ofReal
  change (∫⁻ x, K x) = ENNReal.ofReal (a / (1 - a / R)) at hMass
  simpa only [hMass] using weylDisplacedThermalPosition_pair_displacement_le L hβ hm hD hKm

set_option maxHeartbeats 650000 in
/-- The pair deletion inequality supplies the normalized bound for
the physical energy estimate. -/
theorem ScatteringTrialProfile.weyl_markedPair_normalized_le
    (f : ScatteringTrialProfile L) (v : Interaction) {c P : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    let μ := weylDisplacedThermalPosition L hβ hm D
    let Z := ∫ X, f.factor X.1 X.2 ^ 2 ∂μ
    let A (X : CoherentPositionConfiguration (Torus L)) := f.markedPairCost v c X.1 X.2
    (∫⁻ X, ENNReal.ofReal (A X) ∂μ) ≤ ENNReal.ofReal Z *
      (∫⁻ X, coherentPositionFactorialObservable 2 (f.markedPairKernel v c) X ∂μ) →
    (∫⁻ X, coherentPositionFactorialObservable 2 (f.markedPairKernel v c) X ∂μ) ≤ ENNReal.ofReal P →
    (∫⁻ X, ENNReal.ofReal (A X) ∂μ) ≤ ENNReal.ofReal (Z * P) := by
  intro μ Z A hDel hPair
  have hZ : 0 ≤ Z := integral_nonneg (fun _ ↦ sq_nonneg _)
  rw [ENNReal.ofReal_mul hZ]
  exact hDel.trans (mul_le_mul_right hPair _)

set_option maxHeartbeats 900000 in
/-- The marked pair term of the Weyl trial is bounded by its Jastrow
normalization times the volume, sharp quartic density, and pair energy
mass. The hypotheses supply list deletion and the displacement mass. -/
theorem ScatteringTrialProfile.weyl_markedPair_le_quartic_mul_mass
    (f : ScatteringTrialProfile L) (v : Interaction) (c : ℝ) {E : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    (hMass : (∫⁻ x : Torus L, ENNReal.ofReal (c * f.pairGradient x ^ 2 +
        v.scatteringTrialPairPotential L x / 2 * f.value x ^ 2)) ≤ ENNReal.ofReal E) :
    let μ := weylDisplacedThermalPosition L hβ hm D
    let Z := ∫ X, f.factor X.1 X.2 ^ 2 ∂μ
    let b := massiveIdealBoxDensity L β m
    let A (X : CoherentPositionConfiguration (Torus L)) := f.markedPairCost v c X.1 X.2
    (∫⁻ X, ENNReal.ofReal (A X) ∂μ) ≤ ENNReal.ofReal Z *
      (∫⁻ X, coherentPositionFactorialObservable 2 (f.markedPairKernel v c) X ∂μ) →
    (∫⁻ X, ENNReal.ofReal (A X) ∂μ) ≤
      ENNReal.ofReal (Z * (L.val ^ 3 * localScatteringPolynomial b (D + b) * E)) := by
  intro μ Z b A hDel
  let K (x : Torus L) := ENNReal.ofReal (c * f.pairGradient x ^ 2 +
    v.scatteringTrialPairPotential L x / 2 * f.value x ^ 2)
  have hK : Measurable K := (((f.measurable_pairGradient.pow_const 2).const_mul c).add
    (((v.measurable_scatteringTrialPairPotential L).div_const 2).mul
      (f.measurable_value.pow_const 2))).ennreal_ofReal
  have hJ₀ : 0 ≤ localScatteringPolynomial b (D + b) := by
    have hb₀ : 0 ≤ b := scatteringTrialMassiveThermalDensity_nonneg L hβ hm
    rw [show localScatteringPolynomial b (D + b) = D ^ 2 + 4 * b * D + 2 * b ^ 2 by
      unfold localScatteringPolynomial; ring]
    positivity
  refine f.weyl_markedPair_normalized_le v hβ hm hDel ?_
  change (∫⁻ X, coherentPositionFactorialObservable 2 (fun x ↦ K (x 0 - x 1)) X ∂μ) ≤ _
  rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg L.property.le _) hJ₀),
    ENNReal.ofReal_mul (pow_nonneg L.property.le _)]
  exact (weylDisplacedThermalPosition_pair_displacement_le L hβ hm hD hK).trans
    (mul_le_mul_right hMass _)

end
end BoseEinstein
