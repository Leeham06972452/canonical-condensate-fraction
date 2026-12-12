import BoseEinstein.CanonicalTerminalRectangleTransport

/-! # Common densities for the projected terminal transport laws -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Changing the reference measure preserves the signed law of an integrable
density after multiplication by the Radon–Nikodym factor. -/
theorem withDensityVec_toReal_rnDeriv_mul (κ ν : Measure Ω) [SigmaFinite κ] [SigmaFinite ν]
    (hκ : κ ≪ ν) {f : Ω → ℝ} (hf : Integrable f κ) :
    (ν.withDensityᵥ fun ω ↦ (κ.rnDeriv ν ω).toReal * f ω) = κ.withDensityᵥ f := by
  ext s hs
  rw [withDensityᵥ_apply ((integrable_toReal_rnDeriv_mul_iff hκ).2 hf) hs, withDensityᵥ_apply hf hs,
    setIntegral_toReal_rnDeriv_mul hκ hs]

/-- The Radon–Nikodym density of a finite projected law recovers its signed
measure, so total-variation bounds apply with their original constants. -/
theorem withDensityVec_toReal_rnDeriv (P ν : Measure Ω) [IsFiniteMeasure P] [SigmaFinite ν]
    (hP : P ≪ ν) :
    (ν.withDensityᵥ fun ω ↦ (P.rnDeriv ν ω).toReal) = P.toSignedMeasure := by
  ext s hs
  rw [withDensityᵥ_apply Measure.integrable_toReal_rnDeriv hs,
    Measure.toSignedMeasure_apply_measurable hs, Measure.setIntegral_toReal_rnDeriv' hP hs, measureReal_def]

/-- Projection of a nonnegative integrable weight can be made before or
after taking the signed measure. The projected mass is the same integral. -/
theorem deletionProjectedNonnegativeLaw (κ : Measure Ω) {f : Ω → ℝ}
    (hf : Integrable f κ) (hf₀ : 0 ≤ᵐ[κ] f) {φ : Ω → X} (hφ : Measurable φ) :
    let P := κ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
    let _ : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf.2
    (κ.withDensityᵥ f).map φ = (P.map φ).toSignedMeasure ∧ (P.map φ).real univ = ∫ ω, f ω ∂κ := by
  intro P hFinite
  have hMap : (κ.withDensityᵥ f).map φ = (P.map φ).toSignedMeasure := by
    ext s hs
    rw [VectorMeasure.map_apply _ hφ hs, withDensityᵥ_apply hf (hφ hs),
      Measure.toSignedMeasure_apply_measurable hs, measureReal_def, Measure.map_apply hφ hs]
    change _ = (κ.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) (φ ⁻¹' s)).toReal
    rw [withDensity_apply _ (hφ hs)]
    have hp := ae_restrict_of_ae (s := φ ⁻¹' s) hf₀
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn hp,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]
  refine ⟨hMap, ?_⟩
  rw [← Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, ← hMap,
    VectorMeasure.map_apply _ hφ MeasurableSet.univ, preimage_univ, withDensityᵥ_apply hf MeasurableSet.univ,
    setIntegral_univ]

private theorem toReal_rnDeriv_mono (P Q ν : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [SigmaFinite ν] (hPQ : P ≤ Q) (hQ : Q ≪ ν) :
    (fun ω ↦ (P.rnDeriv ν ω).toReal) ≤ᵐ[ν] fun ω ↦ (Q.rnDeriv ν ω).toReal := by
  have h := ae_le_of_forall_setLIntegral_le_of_sigmaFinite (P.measurable_rnDeriv ν)
    (g := Q.rnDeriv ν) fun s hs _ ↦ by
      rw [Measure.setLIntegral_rnDeriv' ((Measure.absolutelyContinuous_of_le hPQ).trans hQ) hs,
        Measure.setLIntegral_rnDeriv' hQ hs]
      exact hPQ s
  filter_upwards [h, Q.rnDeriv_lt_top ν] with ω hω hFinite
  exact ENNReal.toReal_mono hFinite.ne hω

/-- Enlarging the common reference law leaves the open contribution
unchanged. Its Radon–Nikodym factor can be included in the incoming density. -/
theorem openArmRemainderKernel_mul_rnDeriv (κ ν : Measure Ω) [SigmaFinite κ] [SigmaFinite ν]
    (hκ : κ ≪ ν) {A B : Ω × X → ℝ} (hA : Measurable A) (hB : Measurable B) (x y : X) :
    openArmRemainderKernel ν (fun p ↦ (κ.rnDeriv ν p.1).toReal * A p) B x y =
      openArmRemainderKernel κ A B x y := by
  have hIntegrand : Measurable (fun ω ↦ ENNReal.ofReal (A (ω, x) * B (ω, y))) :=
    ((hA.comp measurable_prodMk_right).mul (hB.comp measurable_prodMk_right)).ennreal_ofReal
  unfold openArmRemainderKernel
  rw [← lintegral_rnDeriv_mul hκ hIntegrand.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [κ.rnDeriv_lt_top ν] with ω hω
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]

/-- The product square root picks up exactly one Radon–Nikodym factor.
The fibre affinity is therefore independent of which dominating measure
is used to express the projected laws. -/
theorem terminalAffinity_integral_rnDeriv_mul (κ ν : Measure Ω) [SigmaFinite κ] [SigmaFinite ν]
    (hκ : κ ≪ ν) (f g : Ω → ℝ) :
    (∫ ω, Real.sqrt (((κ.rnDeriv ν ω).toReal * f ω) * ((κ.rnDeriv ν ω).toReal * g ω)) ∂ν) =
      ∫ ω, Real.sqrt (f ω * g ω) ∂κ := by
  rw [← integral_toReal_rnDeriv_mul hκ]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω ↦ ?_
  let d := (κ.rnDeriv ν ω).toReal
  change Real.sqrt ((d * f ω) * (d * g ω)) = d * Real.sqrt (f ω * g ω)
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    Real.sqrt_mul_self ENNReal.toReal_nonneg]

/-- Rectangle comparison directly from finite projected measures. Accepted
laws need only be dominated by their untransported approximations. Taking
the sum with those approximations as common reference preserves the
closed density projections and their physical fibre affinity. -/
theorem canonicalTerminalRectangle_ge_of_transportMeasuresAffinity
    (b : Box) (v : Interaction) (T : Temperature) (κ : Measure Ω) [SigmaFinite κ]
    {U V : Set (Torus b.side)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    {f g : Ω × Torus b.side → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hOpen : ∀ x ∈ U, ∀ y ∈ V,
      ENNReal.ofReal ρ * ENNReal.ofReal (∫ ω, Real.sqrt (f (ω, x) * g (ω, y)) ∂κ) ≤
        canonicalOpenCycleKernel b v T x y)
    (P Q Pacc Qacc : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure Pacc] [IsFiniteMeasure Qacc] (hSubF : Pacc ≤ P) (hSubG : Qacc ≤ Q)
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ Pacc.real univ) (hMassG : a ≤ Qacc.real univ) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun ω ↦ ∫ x, f (ω, x) ∂μU
    let gMass := fun ω ↦ ∫ y, g (ω, y) ∂μV
    (∀ ω, Integrable (fun x ↦ f (ω, x)) μU) →
    (∀ ω, Integrable (fun y ↦ g (ω, y)) μV) →
    Integrable fMass κ → Integrable gMass κ →
    (∀ ω x, x ∈ U → f (ω, x) ≤ D * fMass ω) →
    (∀ ω y, y ∈ V → g (ω, y) ≤ D * gMass ω) →
    SignedMeasure.totalVariation (κ.withDensityᵥ fMass - P.toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation (κ.withDensityᵥ gMass - Q.toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    (Pacc.toSignedMeasure - Qacc.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ μU μV fMass gMass hfI hgI hfMass hgMass hfProfile hgProfile hErrF hErrG hErrT
  let ν := κ + (P + Q)
  let _ : SigmaFinite ν := by dsimp only [ν]; infer_instance
  have hκ : κ ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hP : P ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left (Measure.le_add_right le_rfl))
  have hQ : Q ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left (Measure.le_add_left le_rfl))
  have hPacc : Pacc ≪ ν := (Measure.absolutelyContinuous_of_le hSubF).trans hP
  have hQacc : Qacc ≪ ν := (Measure.absolutelyContinuous_of_le hSubG).trans hQ
  let d (ω : Ω) := (κ.rnDeriv ν ω).toReal
  let scale (F : Ω × Torus b.side → ℝ) (p : Ω × Torus b.side) := d p.1 * F p
  have hd : Measurable d := (κ.measurable_rnDeriv ν).ennreal_toReal
  have hd₀ (ω : Ω) : 0 ≤ d ω := ENNReal.toReal_nonneg
  have hMeas (F : Ω × Torus b.side → ℝ) (hF : Measurable F) : Measurable (scale F) :=
    (hd.comp measurable_fst).mul hF
  have hNonneg (F : Ω × Torus b.side → ℝ) (hF : ∀ p, 0 ≤ F p) (p : Ω × Torus b.side) :
      0 ≤ scale F p := mul_nonneg (hd₀ p.1) (hF p)
  have hOpen' (x : Torus b.side) (hx : x ∈ U) (y : Torus b.side) (hy : y ∈ V) :
      ENNReal.ofReal ρ * ENNReal.ofReal (∫ ω, Real.sqrt (scale f (ω, x) * scale g (ω, y)) ∂ν) ≤
        canonicalOpenCycleKernel b v T x y := by
    change ENNReal.ofReal ρ * ENNReal.ofReal (∫ ω, Real.sqrt ((d ω * f (ω, x)) * (d ω * g (ω, y))) ∂ν) ≤ _
    rw [terminalAffinity_integral_rnDeriv_mul κ ν hκ (fun ω ↦ f (ω, x)) (fun ω ↦ g (ω, y))]
    exact hOpen x hx y hy
  have hScaleIntegral (F : Ω × Torus b.side → ℝ) (μ' : Measure (Torus b.side)) (ω : Ω) :
      (∫ x, scale F (ω, x) ∂μ') = d ω * ∫ x, F (ω, x) ∂μ' := by
    simp only [scale, integral_const_mul]
  have h := canonicalTerminalRectangle_ge_of_transportAffinity b v T ν hU hV hU₀ hV₀
    (hMeas f hf) (hMeas g hg) (hNonneg f hf₀) (hNonneg g hg₀) hρ hD hOpen'
    (f' := fun ω ↦ (P.rnDeriv ν ω).toReal) (g' := fun ω ↦ (Q.rnDeriv ν ω).toReal)
    (fTransport := fun ω ↦ (Pacc.rnDeriv ν ω).toReal) (gTransport := fun ω ↦ (Qacc.rnDeriv ν ω).toReal)
    Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
    Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
    (toReal_rnDeriv_mono Pacc P ν hSubF hP) (toReal_rnDeriv_mono Qacc Q ν hSubG hQ)
    (a := a) hεF hεG hεT
    (by rwa [Measure.integral_toReal_rnDeriv hPacc]) (by rwa [Measure.integral_toReal_rnDeriv hQacc])
  apply h (fun ω ↦ (hfI ω).const_mul (d ω)) (fun ω ↦ (hgI ω).const_mul (d ω))
  · simp_rw [hScaleIntegral]
    exact (integrable_toReal_rnDeriv_mul_iff hκ).2 hfMass
  · simp_rw [hScaleIntegral]
    exact (integrable_toReal_rnDeriv_mul_iff hκ).2 hgMass
  · intro ω x hx
    change d ω * f (ω, x) ≤ D * (∫ z, scale f (ω, z) ∂μU)
    rw [hScaleIntegral, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfProfile ω x hx) (hd₀ ω)
  · intro ω y hy
    change d ω * g (ω, y) ≤ D * (∫ z, scale g (ω, z) ∂μV)
    rw [hScaleIntegral, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hgProfile ω y hy) (hd₀ ω)
  · simp_rw [hScaleIntegral]
    rw [withDensityVec_toReal_rnDeriv_mul κ ν hκ hfMass, withDensityVec_toReal_rnDeriv P ν hP]
    exact hErrF
  · simp_rw [hScaleIntegral]
    rw [withDensityVec_toReal_rnDeriv_mul κ ν hκ hgMass, withDensityVec_toReal_rnDeriv Q ν hQ]
    exact hErrG
  · rwa [withDensityVec_toReal_rnDeriv Pacc ν hPacc, withDensityVec_toReal_rnDeriv Qacc ν hQacc]

/-- The factored remainder form of the projected-measure comparison. -/
theorem canonicalTerminalRectangle_ge_of_transportMeasures
    (b : Box) (v : Interaction) (T : Temperature) (κ : Measure Ω) [SigmaFinite κ]
    {U V : Set (Torus b.side)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    {A B f g : Ω × Torus b.side → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ p, 0 ≤ A p) (hB₀ : ∀ p, 0 ≤ B p)
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    (hfLe : ∀ p, f p ≤ A p * B p) (hgLe : ∀ p, g p ≤ A p * B p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hOpen : ∀ x ∈ U, ∀ y ∈ V,
      ENNReal.ofReal ρ * openArmRemainderKernel κ A B x y ≤ canonicalOpenCycleKernel b v T x y ∧
      ENNReal.ofReal ρ * openArmRemainderKernel κ A B y x ≤ canonicalOpenCycleKernel b v T y x)
    (P Q Pacc Qacc : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure Pacc] [IsFiniteMeasure Qacc] (hSubF : Pacc ≤ P) (hSubG : Qacc ≤ Q)
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ Pacc.real univ) (hMassG : a ≤ Qacc.real univ) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun ω ↦ ∫ x, f (ω, x) ∂μU
    let gMass := fun ω ↦ ∫ y, g (ω, y) ∂μV
    (∀ ω, Integrable (fun x ↦ f (ω, x)) μU) →
    (∀ ω, Integrable (fun y ↦ g (ω, y)) μV) →
    Integrable fMass κ → Integrable gMass κ →
    (∀ ω x, x ∈ U → f (ω, x) ≤ D * fMass ω) →
    (∀ ω y, y ∈ V → g (ω, y) ≤ D * gMass ω) →
    SignedMeasure.totalVariation (κ.withDensityᵥ fMass - P.toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation (κ.withDensityᵥ gMass - Q.toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    (Pacc.toSignedMeasure - Qacc.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ :=
  canonicalTerminalRectangle_ge_of_transportMeasuresAffinity b v T κ hU hV hU₀ hV₀ hf hg hf₀ hg₀ hρ hD
    (fun x hx y hy ↦ canonicalTerminalAffinity_le_of_remainderKernel b v T κ hA hB hA₀ hB₀ hg₀ hfLe hgLe
      hρ x y (hOpen x hx y hy)) P Q Pacc Qacc hSubF hSubG hεF hεG hεT hMassF hMassG

end
end BoseEinstein
