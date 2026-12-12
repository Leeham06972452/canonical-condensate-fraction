import BoseEinstein.DeletionTransportGibbsSiteSlice
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Terminal intensities in the deletion law -/

namespace BoseEinstein

open Filter MeasureTheory
open private deletionPositionGibbsWeight_update measurable_deletionSiteForbidden
  deletionSiteForbidden_volume_le from BoseEinstein.DeletionTransportGibbsSiteSlice

noncomputable section

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Conditioning a normalized site density on a finite family of hard exclusions
changes the probability of a terminal event by at most the excluded mass. -/
theorem deletionEndpointSiteMass_sub_le
    (s : Finset I) (B : I → Set X) (T : Set X) {f : X → ℝ} {M v : ℝ}
    (hf : Integrable f μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hNorm : (∫ x, f x ∂μ) = 1)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hVol : ∀ i ∈ s, μ.real (B i) ≤ v)
    (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f x ≤ M) (hSmall : M * ((s.card : ℝ) * v) < 1) :
    let W := (⋃ i ∈ s, B i)ᶜ.indicator f
    |(∫ x in T, deletionNormalizedDensity μ W x ∂μ) - ∫ x in T, f x ∂μ| ≤
      M * ((s.card : ℝ) * v) := by
  intro W
  let C := (⋃ i ∈ s, B i)ᶜ
  let Z := ∫ x, W x ∂μ
  let ε := M * ((s.card : ℝ) * v)
  have hC : MeasurableSet C := (MeasurableSet.biUnion s.countable_toSet hB).compl
  have hWInt : Integrable W μ := hf.indicator hC
  have hW₀ : ∀ᵐ x ∂μ, 0 ≤ W x := by
    filter_upwards [hf₀] with x hx
    by_cases h : x ∈ C
    · simpa only [W, C, Set.indicator_of_mem h] using hx
    · simp only [W, C, Set.indicator_of_notMem h, le_refl]
  have hZ : 1 - ε ≤ Z := deletionSingleSite_partition_ge s B hf hNorm hB hVol hM₀ hM
  have hZpos : 0 < Z := (sub_pos.mpr hSmall).trans_le hZ
  have hZle : Z ≤ 1 := by
    rw [← hNorm]
    apply integral_mono_ae hWInt hf
    filter_upwards [hf₀] with x hx
    by_cases h : x ∈ C
    · simp only [W, C, Set.indicator_of_mem h, le_refl]
    · simpa only [W, C, Set.indicator_of_notMem h] using hx
  let q := (∫ x in T, W x ∂μ) / Z
  have hq₀ : 0 ≤ q := div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hW₀)) hZpos.le
  have hq₁ : q ≤ 1 := (div_le_one hZpos).mpr (setIntegral_le_integral hWInt hW₀)
  have hSplit := integral_add_compl (μ := μ.restrict T) hC hf.integrableOn
  rw [← integral_indicator hC, ← integral_indicator hC.compl] at hSplit
  have hNonneg : ∀ᵐ x ∂μ, 0 ≤ Cᶜ.indicator f x := by
    filter_upwards [hf₀] with x hx
    by_cases h : x ∈ Cᶜ
    · simpa only [Set.indicator_of_mem h] using hx
    · simp only [Set.indicator_of_notMem h, le_refl]
  have hLoss₀ : 0 ≤ ∫ x in T, Cᶜ.indicator f x ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae hNonneg)
  have hLoss₁ : (∫ x in T, Cᶜ.indicator f x ∂μ) ≤ 1 - Z := by
    calc
      _ ≤ ∫ x, Cᶜ.indicator f x ∂μ := setIntegral_le_integral (hf.indicator hC.compl) hNonneg
      _ = 1 - Z := by
        rw [integral_indicator hC.compl, setIntegral_compl hC hf, hNorm, ← integral_indicator hC]
  have hqZ : q * Z = ∫ x in T, W x ∂μ := div_mul_cancel₀ _ hZpos.ne'
  change |(∫ x in T, W x / Z ∂μ) - ∫ x in T, f x ∂μ| ≤ ε
  rw [integral_div]
  change |q - ∫ x in T, f x ∂μ| ≤ ε
  change (∫ x in T, W x ∂μ) + (∫ x in T, Cᶜ.indicator f x ∂μ) =
    ∫ x in T, f x ∂μ at hSplit
  have hqLoss₀ : 0 ≤ q * (1 - Z) := mul_nonneg hq₀ (sub_nonneg.mpr hZle)
  have hqLoss₁ : q * (1 - Z) ≤ 1 * (1 - Z) := mul_le_mul_of_nonneg_right hq₁ (sub_nonneg.mpr hZle)
  apply abs_le.mpr
  constructor <;> linarith

/-- The mass of the terminal event in the normalized Gibbs section obtained
by holding all retained positions except the chosen one fixed. -/
def deletionEndpointGibbsSiteMass [Fintype I] [DecidableEq I]
    (E : Finset (I × I)) (f : I → X → ℝ) (bad : X → X → Prop) [DecidableRel bad]
    (u : I → X) (i : I) (T : Set X) : ℝ :=
  ∫ x in T, deletionNormalizedDensity μ (fun z ↦ deletionPositionGibbsWeight E f
    (fun y y' ↦ if bad y y' then 0 else 1) (Function.update u i z)) x ∂μ

/-- The exact coordinate section of the retained Gibbs weight differs from
the normalized unary density by at most the uniform single-site loss.
The section partition is positive on the exterior marginal's support. -/
theorem deletionEndpointGibbsSiteMass_sub_le [Fintype I] [DecidableEq I]
    (E : Finset (I × I)) (f : I → X → ℝ) (bad : X → X → Prop) [DecidableRel bad]
    (u : I → X) (i : I) (T : Set X)
    (hBad : MeasurableSet {z : X × X | bad z.1 z.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2)
    (hf : Integrable (f i) μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f i x) (hf₁ : (∫ x, f i x ∂μ) = 1)
    {M v : ℝ} {d : ℕ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f i x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : (deletionIncidentEdges E i).card ≤ d) (hSmall : M * ((d : ℝ) * v) < 1)
    (hSection : 0 < ∫ x, deletionPositionGibbsWeight E f
      (fun x y ↦ if bad x y then 0 else 1) (Function.update u i x) ∂μ) :
    |deletionEndpointGibbsSiteMass (μ := μ) E f bad u i T - ∫ x in T, f i x ∂μ| ≤
      M * ((d : ℝ) * v) := by
  let W x := deletionPositionGibbsWeight E f
    (fun x y ↦ if bad x y then 0 else 1) (Function.update u i x)
  let s := deletionIncidentEdges E i
  let B := deletionSiteForbidden bad u i
  let g := (⋃ e ∈ s, B e)ᶜ.indicator (f i)
  let C := (∏ b ∈ Finset.univ.erase i, f b (u b)) *
    ∏ e ∈ E.filter (fun e ↦ ¬ (e.1 = i ∨ e.2 = i)), if bad (u e.1) (u e.2) then 0 else 1
  have hFactor (x : X) : W x = C * g x := deletionPositionGibbsWeight_update E f bad u i x
  change 0 < ∫ x, W x ∂μ at hSection
  simp only [hFactor, integral_const_mul] at hSection
  have hC : C ≠ 0 := (mul_ne_zero_iff.mp hSection.ne').1
  have hNormalized (x : X) : deletionNormalizedDensity μ W x = deletionNormalizedDensity μ g x := by
    simp only [deletionNormalizedDensity, hFactor, integral_const_mul, mul_div_mul_left _ _ hC]
  have hCast : (s.card : ℝ) ≤ d := by exact_mod_cast hD
  have hCap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCast hv) hM₀
  change |(∫ x in T, deletionNormalizedDensity μ W x ∂μ) - ∫ x in T, f i x ∂μ| ≤ _
  simp only [hNormalized]
  exact (deletionEndpointSiteMass_sub_le s B T hf hf₀ hf₁
    (fun e _ ↦ measurable_deletionSiteForbidden bad hBad u i e)
    (fun e he ↦ deletionSiteForbidden_volume_le μ bad hSym hVol u i e
      (hNoLoop e (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2)
    hM₀ hM (hCap.trans_lt hSmall)).trans hCap

/-- The intensity of the retained labels based at a terminal site. -/
def deletionEndpointIntensity (labels : Finset I) (T : Set X) (α : ℝ)
    (f : I → X → ℝ) : ℝ :=
  (∑ i ∈ labels, ∫ x in T, f i x ∂μ) / (α * μ.real T)

/-- The probability of choosing a given retained label is proportional to its
single-site probability of hitting the terminal set. -/
def deletionEndpointLabelProbability [DecidableEq I] (labels : Finset I) (T : Set X) (f : I → X → ℝ)
    (i : I) : ℝ :=
  if i ∈ labels then (∫ x in T, f i x ∂μ) / ∑ j ∈ labels, ∫ x in T, f j x ∂μ else 0

/-- The volume of the terminal set cancels in the selection probability.
The retained marking scale and the lower intensity bound yield the inverse
mesh-width estimate used for endpoint labels. -/
theorem deletionEndpointLabelProbability_le [DecidableEq I]
    (labels : Finset I) (T : Set X) (f : I → X → ℝ) {α r c G δ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hc : 0 < c) (hG : 0 ≤ G) (hδ : 0 < δ)
    (hT : 0 < μ.real T) (hScale : c * r ≤ α * r ^ 3)
    (hf : ∀ i ∈ labels, Integrable (f i) μ)
    (hUpper : ∀ i ∈ labels, ∀ᵐ x ∂μ, f i x ≤ G / r ^ 3)
    (hIntensity : δ / 2 ≤ deletionEndpointIntensity (μ := μ) labels T α f) (i : I) :
    deletionEndpointLabelProbability (μ := μ) labels T f i ≤ (2 * G / (δ * c)) / r := by
  have hD := mul_pos hα hT
  have hMass := (le_div_iff₀ hD).mp hIntensity
  have hLower : 0 < δ / 2 * (α * μ.real T) := mul_pos (by positivity) hD
  have hC : 0 ≤ 2 * G / (δ * c) := by positivity
  by_cases hi : i ∈ labels
  · have hBound : (∫ x in T, f i x ∂μ) ≤ μ.real T * (G / r ^ 3) := by
      calc
        _ ≤ ∫ _ in T, G / r ^ 3 ∂μ :=
          setIntegral_mono_ae (hf i hi).integrableOn (integrable_const _).integrableOn (hUpper i hi)
        _ = _ := by simp [smul_eq_mul]
    have hDen : 0 < ∑ j ∈ labels, ∫ x in T, f j x ∂μ := hLower.trans_le hMass
    rw [deletionEndpointLabelProbability, ite_eq_left hi]
    calc
      _ ≤ (μ.real T * (G / r ^ 3)) / (δ / 2 * (α * μ.real T)) :=
        (div_le_div_of_nonneg_right hBound hDen.le).trans
          (div_le_div_of_nonneg_left (by positivity) hLower hMass)
      _ = 2 * G / (δ * (α * r ^ 3)) := by field_simp [hT.ne', hα.ne', hδ.ne', hr.ne']
      _ ≤ 2 * G / (δ * (c * r)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hScale hδ.le)
      _ = _ := by rw [div_div, mul_assoc]
  · simpa only [deletionEndpointLabelProbability, ite_eq_right hi] using div_nonneg hC hr.le

variable {Ω Y : Type*} [ambient : MeasurableSpace Ω] [MeasurableSpace Y]

private theorem deletionEndpoint_scaledErrors_le [Fintype I] [DecidableEq I]
    (labels : Finset I) (q p : I → ℝ) {D ε : ℝ} {n : ℕ}
    (hD : 0 < D) (hε : 0 ≤ ε) (hn : labels.card ≤ n)
    (hErr : ∀ i, |q i - p i| ≤ if i ∈ labels then ε else 0) :
    (∑ i, |(q i - p i) / D|) ≤ (n : ℝ) * ε / D := by
  calc
    _ = (∑ i, |q i - p i|) / D := by simp only [abs_div, abs_of_pos hD, Finset.sum_div]
    _ ≤ (∑ i, if i ∈ labels then ε else 0) / D :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ ↦ hErr i)) hD.le
    _ = (labels.card : ℝ) * ε / D := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε) hD.le

/-- The observed retained count controls the mean absolute deviation of the
unary intensity when the exact intensities give its conditional expectation. -/
theorem deletionEndpointIntensity_integral_abs_sub_le [Fintype I] [DecidableEq I]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {m : MeasurableSpace Ω}
    (hm : m ≤ ambient) (observed : Ω → ℝ) (hObserved : Integrable observed ν)
    (labels : Ω → Finset I) (q p : I → Ω → ℝ) {α V ε e : ℝ} {n : ℕ}
    (hα : 0 < α) (hV : 0 < V) (hε : 0 ≤ ε) (hp : ∀ i, Integrable (p i) ν)
    (hRetained : ∀ᵐ ω ∂ν, (labels ω).card ≤ n ∧ ∀ i,
      |q i ω - p i ω| ≤ if i ∈ labels ω then ε else 0)
    (hConditional : ν[observed | m] =ᵐ[ν] fun ω ↦ (∑ i, q i ω) / (α * V)) :
    (∫ ω, |(∑ i, p i ω) / (α * V) - e| ∂ν) ≤
      (∫ ω, |observed ω - e| ∂ν) + (n : ℝ) * ε / (α * V) := by
  let D := α * V
  let η := (n : ℝ) * ε / D
  let L (ω : Ω) := (∑ i, p i ω) / D
  let A := ν[observed | m]
  have hL : Integrable L ν := (integrable_finsetSum _ (fun i _ ↦ hp i)).div_const D
  have hA : Integrable A ν := integrable_condExp
  have hAbs : Integrable (fun ω ↦ |A ω - e|) ν := (hA.sub (integrable_const e)).abs
  have hBound : ∀ᵐ ω ∂ν, |L ω - e| ≤ |A ω - e| + η := by
    filter_upwards [hRetained, hConditional] with ω hω hq
    have hErr := deletionEndpoint_scaledErrors_le (labels ω) (fun i ↦ q i ω) (fun i ↦ p i ω)
      (D := D) (mul_pos hα hV) hε hω.1 hω.2
    have hDiff : A ω - L ω = ∑ i, (q i ω - p i ω) / D := by
      change ν[observed | m] ω - (∑ i, p i ω) / D = _
      rw [hq, ← Finset.sum_div, Finset.sum_sub_distrib, sub_div]
    have hDiffLe : |L ω - A ω| ≤ η := by
      rw [abs_sub_comm, hDiff]
      exact (Finset.abs_sum_le_sum_abs _ _).trans hErr
    have hTriangle := abs_add_le (L ω - A ω) (A ω - e)
    rw [sub_add_sub_cancel] at hTriangle
    linarith
  have hJensen : (∫ ω, |A ω - e| ∂ν) ≤ ∫ ω, |observed ω - e| ∂ν := by
    have hCenter := condExp_sub hObserved (integrable_const e) m
    rw [condExp_const (μ := ν) hm e] at hCenter
    calc
      _ = ∫ ω, |ν[(fun ω ↦ observed ω - e) | m] ω| ∂ν := by
        apply integral_congr_ae
        filter_upwards [hCenter] with ω hω
        exact congrArg abs hω.symm
      _ ≤ _ := integral_abs_condExp_le _
  calc
    _ ≤ ∫ ω, |A ω - e| + η ∂ν := integral_mono_ae (hL.sub (integrable_const e)).abs
      (hAbs.add (integrable_const η)) hBound
    _ = (∫ ω, |A ω - e| ∂ν) + η := by
      rw [integral_add hAbs (integrable_const η)]
      simp [probReal_univ]
    _ ≤ _ := add_le_add hJensen le_rfl

/-- Each label has its own map to the remainder space. Additional random
names can be included in the reference probability space. -/
def deletionEndpointRemainderMeasure [Fintype I] (ν : Measure Ω)
    (remainder : I → Ω → Y) (weight : I → Ω → ℝ) (α V : ℝ) : SignedMeasure Y :=
  ∑ i, (ν.withDensityᵥ fun ω ↦ weight i ω / (α * V)).map (remainder i)

/-- Under a uniform per-label replacement error, the total mass norm on the
common remainder space costs at most the retained count cap times the
single-site error, divided by the marking rate and terminal volume. -/
theorem deletionEndpointRemainderMeasure_totalVariation_le [Fintype I] [DecidableEq I]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (remainder : I → Ω → Y)
    (hRem : ∀ i, Measurable (remainder i))
    (labels : Ω → Finset I) (exactMass unaryMass : I → Ω → ℝ) {α V ε : ℝ} {n : ℕ}
    (hα : 0 < α) (hV : 0 < V) (hε : 0 ≤ ε)
    (hExact : ∀ i, Integrable (exactMass i) ν) (hUnary : ∀ i, Integrable (unaryMass i) ν)
    (hRetained : ∀ᵐ ω ∂ν, (labels ω).card ≤ n ∧ ∀ i,
      |exactMass i ω - unaryMass i ω| ≤ if i ∈ labels ω then ε else 0) :
    (deletionEndpointRemainderMeasure ν remainder exactMass α V -
      deletionEndpointRemainderMeasure ν remainder unaryMass α V).totalVariation Set.univ ≤
      ENNReal.ofReal ((n : ℝ) * ε / (α * V)) := by
  let D := α * V
  let err (i : I) (ω : Ω) := (exactMass i ω - unaryMass i ω) / D
  have hD : 0 < D := mul_pos hα hV
  have hInt (i : I) : Integrable (err i) ν := ((hExact i).sub (hUnary i)).div_const D
  have hDiff : deletionEndpointRemainderMeasure ν remainder exactMass α V -
      deletionEndpointRemainderMeasure ν remainder unaryMass α V =
      ∑ i, (ν.withDensityᵥ (err i)).map (remainder i) := by
    unfold deletionEndpointRemainderMeasure
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [err, D, sub_div, withDensityᵥ_sub' ((hExact i).div_const _) ((hUnary i).div_const _),
      ← VectorMeasure.mapGm_apply, map_sub]
  have hMass (i : I) : (ν.withDensityᵥ (err i)).variation Set.univ =
      ENNReal.ofReal (∫ ω, ‖err i ω‖ ∂ν) := by
    rw [Measure.variation_withDensityᵥ (hInt i), withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ofReal_integral_norm_eq_lintegral_enorm (hInt i)]
  have hPoint : ∀ᵐ ω ∂ν, (∑ i, ‖err i ω‖) ≤ (n : ℝ) * ε / D := by
    filter_upwards [hRetained] with ω hω
    simpa only [err, Real.norm_eq_abs] using
      deletionEndpoint_scaledErrors_le (labels ω) (fun i ↦ exactMass i ω) (fun i ↦ unaryMass i ω)
        hD hε hω.1 hω.2
  rw [SignedMeasure.totalVariation_eq_variation, hDiff]
  calc
    _ ≤ (∑ i, ((ν.withDensityᵥ (err i)).map (remainder i)).variation) Set.univ :=
      VectorMeasure.variation_finsetSum_le _ _ Set.univ
    _ ≤ ∑ i, (ν.withDensityᵥ (err i)).variation Set.univ := by
      rw [Measure.finsetSum_apply]
      apply Finset.sum_le_sum
      intro i hi
      simpa only [Measure.map_apply (hRem i) MeasurableSet.univ, Set.preimage_univ] using
        (VectorMeasure.variation_map_le (μ := ν.withDensityᵥ (err i)) (φ := remainder i)) Set.univ
    _ = ENNReal.ofReal (∫ ω, ∑ i, ‖err i ω‖ ∂ν) := by
      simp_rw [hMass]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ integral_nonneg (fun ω ↦ norm_nonneg _)),
        integral_finsetSum _ (fun i _ ↦ (hInt i).norm)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∫ _ : Ω, (n : ℝ) * ε / D ∂ν :=
          integral_mono_ae (integrable_finsetSum _ (fun i _ ↦ (hInt i).norm)) (integrable_const _) hPoint
        _ = _ := by simp [probReal_univ, D]

/-- The exact Gibbs deletion weights can be replaced by the one-body endpoint
weights on the common remainder space. The geometric edge-volume, degree,
density, and retained count caps enter before taking the reference average. -/
theorem deletionEndpointRemainderMeasure_totalVariation_le_of_Gibbs
    [Fintype I] [DecidableEq I] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (remainder : I → Ω → Y) (hRem : ∀ i, Measurable (remainder i))
    (labels : Ω → Finset I) (edges : Ω → Finset (I × I)) (f : Ω → I → X → ℝ)
    (u : Ω → I → X) (bad : X → X → Prop) [DecidableRel bad] (T : Set X)
    (hBad : MeasurableSet {z : X × X | bad z.1 z.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    {α M v : ℝ} {d n : ℕ} (hα : 0 < α) (hT : 0 < μ.real T)
    (hM : 0 ≤ M) (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hSmall : M * ((d : ℝ) * v) < 1)
    (hCaps : ∀ᵐ ω ∂ν, (labels ω).card ≤ n ∧ (∀ e ∈ edges ω, e.1 ≠ e.2) ∧
      ∀ i ∈ labels ω, Integrable (f ω i) μ ∧ (∀ᵐ x ∂μ, 0 ≤ f ω i x) ∧
        (∫ x, f ω i x ∂μ) = 1 ∧ (∀ᵐ x ∂μ, f ω i x ≤ M) ∧
        (deletionIncidentEdges (edges ω) i).card ≤ d ∧
        0 < ∫ x, deletionPositionGibbsWeight (edges ω) (f ω)
          (fun x y ↦ if bad x y then 0 else 1) (Function.update (u ω) i x) ∂μ) :
    let q i ω := if i ∈ labels ω then
      deletionEndpointGibbsSiteMass (μ := μ) (edges ω) (f ω) bad (u ω) i T else 0
    let p i ω := if i ∈ labels ω then (∫ x in T, f ω i x ∂μ) else 0
    (∀ i, Integrable (q i) ν) → (∀ i, Integrable (p i) ν) →
    (deletionEndpointRemainderMeasure ν remainder q α (μ.real T) -
      deletionEndpointRemainderMeasure ν remainder p α (μ.real T)).totalVariation Set.univ ≤
      ENNReal.ofReal ((n : ℝ) * (M * ((d : ℝ) * v)) / (α * μ.real T)) := by
  intro q p hq hp
  apply deletionEndpointRemainderMeasure_totalVariation_le ν remainder hRem labels q p
    hα hT (by positivity) hq hp
  filter_upwards [hCaps] with ω hω
  refine ⟨hω.1, fun i ↦ ?_⟩
  by_cases hi : i ∈ labels ω
  · obtain ⟨hf, hf₀, hf₁, hUpper, hD, hSection⟩ := hω.2.2 i hi
    simpa only [q, p, ite_eq_left hi] using
      deletionEndpointGibbsSiteMass_sub_le (edges ω) (f ω) bad (u ω) i T
        hBad hSym hω.2.1 hf hf₀ hf₁ hM hUpper hv hVol hD hSmall hSection
  · simp only [q, p, ite_eq_right hi, sub_self, abs_zero, le_refl]

end
end BoseEinstein
