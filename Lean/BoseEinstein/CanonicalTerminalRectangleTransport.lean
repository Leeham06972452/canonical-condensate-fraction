import BoseEinstein.BelowCriticalTerminalKernel
import BoseEinstein.CanonicalDeletionTransportAffinity
import BoseEinstein.CanonicalOpenCycleSymmetry
import BoseEinstein.OpenArmReconstruction

/-! # From the transported deletion laws to a physical terminal rectangle -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The normalized law within a terminal set does not depend on the
normalization of the reference volume. -/
theorem terminalEndpointMeasure_uniformInsertedRoot (L : SideLength) (U : Set (Torus L)) :
    terminalEndpointMeasure (uniformInsertedRoot L) U = terminalEndpointMeasure volume U := by
  let c := (ENNReal.ofReal (L.val ^ 3))⁻¹
  have hc₀ : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hc₁ : c ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos L.property _)).ne'
  change terminalEndpointMeasure (c • volume) U = terminalEndpointMeasure volume U
  rw [terminalEndpointMeasure, terminalEndpointMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_smul, smul_smul, ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc₁)]
  rw [mul_right_comm, ENNReal.inv_mul_cancel hc₀ hc₁, one_mul]

private theorem ae_mem_terminalEndpointMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂terminalEndpointMeasure μ U, x ∈ U := by
  change terminalEndpointMeasure μ U Uᶜ = 0
  simp [terminalEndpointMeasure, Measure.restrict_apply hU.compl]

private theorem integrable_sqrt_mul_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    Integrable (fun x ↦ Real.sqrt (f x * g x)) μ := by
  refine ((hf.add hg).div_const 2).mono_nonneg
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable))
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) (Eventually.of_forall fun x ↦ ?_)
  change _ ≤ (f x + g x) / 2
  apply (Real.sqrt_le_iff).2
  exact ⟨div_nonneg (add_nonneg (hf₀ x) (hg₀ x)) (by norm_num),
    by nlinarith only [sq_nonneg (f x - g x)]⟩

private theorem integrable_prod_of_nonneg_sections {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {κ : Measure Ω} {μ : Measure X} [SFinite μ]
    {f : Ω × X → ℝ} (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p)
    (hfI : ∀ ω, Integrable (fun x ↦ f (ω, x)) μ) (hMass : Integrable (fun ω ↦ ∫ x, f (ω, x) ∂μ) κ) :
    Integrable f (κ.prod μ) := by
  refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨Eventually.of_forall hfI, ?_⟩
  simpa only [Real.norm_of_nonneg (hf₀ _)] using hMass

/-- Summing physical endpoint terms and multiplying each by a nonnegative
coefficient independent of the endpoint preserves their uniform profile. -/
theorem terminalEndpointSum_le_mean {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (s : Finset ι) (c : ι → ℝ) (f : ι → X → ℝ) {D : ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, Integrable (f i) μ)
    (hProfile : ∀ i ∈ s, ∀ x ∈ U, f i x ≤ D * ∫ y, f i y ∂μ) :
    Integrable (fun x ↦ ∑ i ∈ s, c i * f i x) μ ∧
      ∀ x ∈ U, (∑ i ∈ s, c i * f i x) ≤ D * ∫ y, ∑ i ∈ s, c i * f i y ∂μ := by
  have hI (i : ι) (hi : i ∈ s) : Integrable (fun x ↦ c i * f i x) μ := (hf i hi).const_mul _
  refine ⟨integrable_finsetSum s hI, fun x hx ↦ ?_⟩
  rw [integral_finsetSum s hI, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hProfile i hi x hx) (hc i hi)

/-- A common transport comparison at unit density gives a rectangle lower
bound for the actual physical canonical kernel. The factor ρ converts
the deletion intensity to physical density. The comparison on each fibre
may come directly from the physical closed diagonal laws. -/
theorem canonicalTerminalRectangle_ge_of_transportAffinity {Ω : Type*} [MeasurableSpace Ω]
    (b : Box) (v : Interaction) (T : Temperature) (κ : Measure Ω) [SFinite κ]
    {U V : Set (Torus b.side)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    {f g : Ω × Torus b.side → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hOpen : ∀ x ∈ U, ∀ y ∈ V,
      ENNReal.ofReal ρ * ENNReal.ofReal (∫ ω, Real.sqrt (f (ω, x) * g (ω, y)) ∂κ) ≤
        canonicalOpenCycleKernel b v T x y)
    {f' g' fTransport gTransport : Ω → ℝ}
    (hf' : Integrable f' κ) (hg' : Integrable g' κ)
    (hfT : Integrable fTransport κ) (hgT : Integrable gTransport κ)
    (hDomF : fTransport ≤ᵐ[κ] f') (hDomG : gTransport ≤ᵐ[κ] g')
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ ∫ ω, fTransport ω ∂κ) (hMassG : a ≤ ∫ ω, gTransport ω ∂κ) :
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
    SignedMeasure.totalVariation (κ.withDensityᵥ fMass - κ.withDensityᵥ f') univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation (κ.withDensityᵥ gMass - κ.withDensityᵥ g') univ ≤ ENNReal.ofReal εG →
    SignedMeasure.totalVariation (κ.withDensityᵥ fTransport - κ.withDensityᵥ gTransport) univ ≤
      ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ μU μV fMass gMass hfI hgI hfMass hgMass hfProfile hgProfile hErrF hErrG hErrT
  have hμU : terminalEndpointMeasure μ U = μU := terminalEndpointMeasure_uniformInsertedRoot b.side U
  have hμV : terminalEndpointMeasure μ V = μV := terminalEndpointMeasure_uniformInsertedRoot b.side V
  let _ : IsProbabilityMeasure μU :=
    hμU ▸ isProbabilityMeasure_terminalEndpointMeasure μ hU₀
  let _ : IsProbabilityMeasure μV :=
    hμV ▸ isProbabilityMeasure_terminalEndpointMeasure μ hV₀
  have hfMass₀ ω : 0 ≤ fMass ω := integral_nonneg fun x ↦ hf₀ (ω, x)
  have hgMass₀ ω : 0 ≤ gMass ω := integral_nonneg fun y ↦ hg₀ (ω, y)
  have hAffinity := deletionAffinity_ge_of_transport_totalVariation hfMass hgMass hf' hg' hfT hgT
    (Eventually.of_forall hfMass₀) (Eventually.of_forall hgMass₀) hDomF hDomG
    hεF hεG hεT hMassF hMassG hErrF hErrG hErrT
  have hF (ω : Ω) : Integrable (fun p : Torus b.side × Torus b.side ↦ f (ω, p.1)) (μU.prod μV) :=
    (hfI ω).comp_fst μV
  have hG (ω : Ω) : Integrable (fun p : Torus b.side × Torus b.side ↦ g (ω, p.2)) (μU.prod μV) :=
    (hgI ω).comp_snd μU
  have hFMass : Integrable (fun ω ↦ ∫ p, f (ω, p.1) ∂μU.prod μV) κ := by
    convert hfMass using 1
    funext ω
    rw [integral_fun_fst (μ := μU) (ν := μV) (fun x ↦ f (ω, x)), probReal_univ, one_smul]
  have hGMass : Integrable (fun ω ↦ ∫ p, g (ω, p.2) ∂μU.prod μV) κ := by
    convert hgMass using 1
    funext ω
    rw [integral_fun_snd (μ := μU) (ν := μV) (fun y ↦ g (ω, y)), probReal_univ, one_smul]
  have hFullF := integrable_prod_of_nonneg_sections (hf.comp (measurable_fst.prodMk measurable_snd.fst))
    (fun _ ↦ hf₀ _) hF hFMass
  have hFullG := integrable_prod_of_nonneg_sections (hg.comp (measurable_fst.prodMk measurable_snd.snd))
    (fun _ ↦ hg₀ _) hG hGMass
  have hFull := integrable_sqrt_mul_of_nonneg hFullF hFullG (fun _ ↦ hf₀ _) (fun _ ↦ hg₀ _)
  have hMean := integrable_sqrt_mul_of_nonneg hfMass hgMass hfMass₀ hgMass₀
  let r := ENNReal.ofReal ρ
  let K (p : Torus b.side × Torus b.side) := r⁻¹ * canonicalOpenCycleKernel b v T p.1 p.2
  have hr₀ : r ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
  have hr₁ : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hScale {q k : ℝ≥0∞} (h : r * q ≤ k) : q ≤ r⁻¹ * k := by
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hr₀ hr₁, one_mul] using
      mul_le_mul' (le_refl r⁻¹) h
  have hAEU := ae_mem_terminalEndpointMeasure (volume : Measure (Torus b.side)) hU
  have hAEV := ae_mem_terminalEndpointMeasure (volume : Measure (Torus b.side)) hV
  have hAEP : ∀ᵐ p ∂μU.prod μV, p ∈ U ×ˢ V := (Measure.ae_prod_mem_iff_ae_ae_mem (hU.prod hV)).mpr <| by
    filter_upwards [hAEU] with x hx
    filter_upwards [hAEV] with y hy
    exact ⟨hx, hy⟩
  have hLower : ∀ᵐ p ∂μU.prod μV,
      ENNReal.ofReal (∫ ω, Real.sqrt (f (ω, p.1) * g (ω, p.2)) ∂κ) ≤ K p := by
    filter_upwards [hAEP] with p hp
    exact hScale (hOpen p.1 hp.1 p.2 hp.2)
  have hRect := terminalKernelMass_ge_of_deletionAffinity κ μ μ hU₀ hV₀
    (fun ω x ↦ f (ω, x)) (fun ω y ↦ g (ω, y)) K (a := a - εT / 2 - εF - εG) hD
  rw [hμU, hμV] at hRect
  have h := hRect hfI hgI (fun ω x ↦ hf₀ (ω, x)) (fun ω y ↦ hg₀ (ω, y))
    (fun ω ↦ hAEU.mono (hfProfile ω)) (fun ω ↦ hAEV.mono (hgProfile ω)) hFull hMean hLower hAffinity
  calc
    _ = r * (ENNReal.ofReal ((a - εT / 2 - εF - εG) / D) * (μ U * μ V)) := by
      rw [ENNReal.ofReal_mul hρ.le, mul_assoc]
    _ ≤ r * (∫⁻ p in U ×ˢ V, K p ∂μ.prod μ) := mul_le_mul' le_rfl h
    _ = _ := by
      dsimp only [K]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hr₀), ← mul_assoc,
        ENNReal.mul_inv_cancel hr₀ hr₁, one_mul]

/-- Bounds in both directions for a factored remainder kernel imply the
physical fibre-affinity comparison used by rectangle transport. -/
theorem canonicalTerminalAffinity_le_of_remainderKernel {Ω : Type*} [MeasurableSpace Ω]
    (b : Box) (v : Interaction) (T : Temperature) (κ : Measure Ω)
    {A B f g : Ω × Torus b.side → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ p, 0 ≤ A p) (hB₀ : ∀ p, 0 ≤ B p) (hg₀ : ∀ p, 0 ≤ g p)
    (hfLe : ∀ p, f p ≤ A p * B p) (hgLe : ∀ p, g p ≤ A p * B p)
    {ρ : ℝ} (hρ : 0 < ρ) (x y : Torus b.side)
    (hOpen : ENNReal.ofReal ρ * openArmRemainderKernel κ A B x y ≤ canonicalOpenCycleKernel b v T x y ∧
      ENNReal.ofReal ρ * openArmRemainderKernel κ A B y x ≤ canonicalOpenCycleKernel b v T y x) :
    ENNReal.ofReal ρ * ENNReal.ofReal (∫ ω, Real.sqrt (f (ω, x) * g (ω, y)) ∂κ) ≤
      canonicalOpenCycleKernel b v T x y := by
  let r := ENNReal.ofReal ρ
  let K (p : Torus b.side × Torus b.side) := r⁻¹ * canonicalOpenCycleKernel b v T p.1 p.2
  have hr₀ : r ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
  have hr₁ : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hScale {a k : ℝ≥0∞} (h : r * a ≤ k) : a ≤ r⁻¹ * k := by
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hr₀ hr₁, one_mul] using
      mul_le_mul' (le_refl r⁻¹) h
  have hSymm : K (y, x) = K (x, y) := congrArg (r⁻¹ * ·) (canonicalOpenCycleKernel_symm b v T y x)
  have hAffinity := affinity_le_of_openArmRemainderKernel κ hA hB hA₀ hB₀ hg₀ hfLe hgLe K
    hSymm (hScale hOpen.1) (hScale hOpen.2)
  have h := mul_le_mul' (le_refl r) hAffinity
  change r * ENNReal.ofReal _ ≤ r * (r⁻¹ * canonicalOpenCycleKernel b v T x y) at h
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hr₀ hr₁, one_mul] at h

/-- A factored remainder kernel in both orientations gives the rectangle
comparison through its pointwise fibre affinity. -/
theorem canonicalTerminalRectangle_ge_of_transport {Ω : Type*} [MeasurableSpace Ω]
    (b : Box) (v : Interaction) (T : Temperature) (κ : Measure Ω) [SFinite κ]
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
    {f' g' fTransport gTransport : Ω → ℝ}
    (hf' : Integrable f' κ) (hg' : Integrable g' κ)
    (hfT : Integrable fTransport κ) (hgT : Integrable gTransport κ)
    (hDomF : fTransport ≤ᵐ[κ] f') (hDomG : gTransport ≤ᵐ[κ] g')
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ ∫ ω, fTransport ω ∂κ) (hMassG : a ≤ ∫ ω, gTransport ω ∂κ) :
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
    SignedMeasure.totalVariation (κ.withDensityᵥ fMass - κ.withDensityᵥ f') univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation (κ.withDensityᵥ gMass - κ.withDensityᵥ g') univ ≤ ENNReal.ofReal εG →
    SignedMeasure.totalVariation (κ.withDensityᵥ fTransport - κ.withDensityᵥ gTransport) univ ≤
      ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ :=
  canonicalTerminalRectangle_ge_of_transportAffinity b v T κ hU hV hU₀ hV₀ hf hg hf₀ hg₀ hρ hD
    (fun x hx y hy ↦ canonicalTerminalAffinity_le_of_remainderKernel b v T κ hA hB hA₀ hB₀ hg₀ hfLe hgLe
      hρ x y (hOpen x hx y hy)) hf' hg' hfT hgT hDomF hDomG hεF hεG hεT hMassF hMassG

/-- Bounds on both retained terminal intensities and on rejection give the
common accepted mass used as the starting mass in the rectangle comparison. -/
theorem terminalAcceptedDeletionMass_ge_of_supply {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f g accept : Ω → ℝ}
    {e δ errF errG reject : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    (hf : Measurable f) (hg : Measurable g) (hfI : Integrable f ν) (hgI : Integrable g ν)
    (hAccept : Measurable accept) (hProb : ∀ᵐ ω ∂ν, accept ω ∈ Icc (0 : ℝ) 1)
    (hErrF : (∫ ω, |f ω - e| ∂ν) ≤ errF) (hErrG : (∫ ω, |g ω - e| ∂ν) ≤ errG)
    (hReject : (∫ ω, 1 - accept ω ∂ν) ≤ reject) :
    e - 2 * (errF + errG) - e * reject ≤ ∫ ω, commonDeletionWeight e δ (f ω) (g ω) * accept ω ∂ν := by
  have hMass := integral_commonDeletionWeight_mul_accept_ge hδ₀ hδ hf hg hfI hgI hAccept hProb
  have hLoss : 2 * ((∫ ω, |f ω - e| ∂ν) + ∫ ω, |g ω - e| ∂ν) ≤ 2 * (errF + errG) :=
    mul_le_mul_of_nonneg_left (add_le_add hErrF hErrG) (by norm_num)
  have hReject' := mul_le_mul_of_nonneg_left hReject (hδ₀.trans hδ)
  linarith only [hLoss, hReject', hMass]

/-- A uniform total loss budget and terminal profile bound give exactly the
physical density parameter of the below-critical terminal cube criterion.
The loss and the profile may vary with the terminal pair before applying
their uniform bounds. -/
theorem terminalCubeKernelLowerBound_of_transportBudget
    (b : Box) (v : Interaction) (T : Temperature) {m n : ℕ} {w ρ e loss d : ℝ} (hρ : 0 ≤ ρ)
    (hPair : ∀ i j : Fin 3 → Fin m, i ≠ j → ∀ k l : Fin 3 → Fin n,
      ∃ a εF εG εT D : ℝ, 0 < D ∧ D ≤ 1 + d ∧ e - loss ≤ a - εT / 2 - εF - εG ∧
        let μ := uniformInsertedRoot b.side
        let U := torusTerminalCube b.side i w k
        let V := torusTerminalCube b.side j w l
        ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
          ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ) :
    TerminalCubeKernelLowerBound b v T m n w (ρ * ((e - loss) / (1 + d))) := by
  intro i j hij k l
  obtain ⟨a, εF, εG, εT, D, hD, hDmax, hBudget, hRect⟩ := hPair i j hij k l
  have hPos := hD.trans_le hDmax
  by_cases he : 0 ≤ e - loss
  · have hFrac : (e - loss) / (1 + d) ≤ (a - εT / 2 - εF - εG) / D :=
      (div_le_div_of_nonneg_left he hD hDmax).trans (div_le_div_of_nonneg_right hBudget hD.le)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hFrac hρ)) le_rfl).trans hRect
  · have hZero := ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hρ
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) hPos.le))
    rw [hZero, zero_mul]
    exact bot_le

end
end BoseEinstein
