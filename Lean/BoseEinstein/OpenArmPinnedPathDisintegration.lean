import BoseEinstein.OpenArmCanonicalPinnedKernel
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # The actual joint path and endpoint law -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Sampling the free endpoint law and then the canonical pinned path recovers
the free path law exactly. -/
theorem freePathLaw_eq_comp_freePinnedPathKernel (b : Box) {t : ℝ} (ht : 0 < t) :
    freePathLaw b.particles b.side t = freePinnedPathKernel b t ∘ₘ
      (EndpointVolume b).withDensity (bridgeEndpointKernel b t (fun _ ↦ 1)) := by
  ext S hS
  let f : ConfigurationPath b.particles b.side → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hS
  have hF := lintegral_freePath_weightedEndpoints b ht hf
    (measurable_const : Measurable (fun _ : LabelledEndpoints b ↦ (1 : ℝ≥0∞)))
  simp only [mul_one] at hF
  have hI : (∫⁻ ω, f ω ∂freePathLaw b.particles b.side t) = freePathLaw b.particles b.side t S :=
    lintegral_indicator_one hS
  rw [hI] at hF
  rw [Measure.bind_apply hS (freePinnedPathKernel b t).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_bridgeEndpointKernel b t measurable_const)
      ((freePinnedPathKernel b t).measurable_coe hS)]
  rw [hF]
  apply lintegral_congr
  intro p
  change bridgeEndpointKernel b t (S.indicator fun _ ↦ 1) p =
    bridgeEndpointKernel b t (fun _ ↦ 1) p * freePinnedPathLaw b t p S
  obtain ⟨h₀, hTop⟩ := freeEndpointKernel_pos_ne_top b ht p
  rw [freePinnedPathLaw_apply b t p hS, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h₀.ne' hTop, one_mul]

/-- The common pinned measure is supported on pairs consisting of a path
and its own endpoints. Thus the disintegration recovers their joint law. -/
theorem freePathLaw_map_endpoints_path_eq_compProd (b : Box) {t : ℝ} (ht : 0 < t) :
    (freePathLaw b.particles b.side t).map (fun ω ↦ (pathEndpoints b ω, ω)) =
      ((EndpointVolume b).withDensity (bridgeEndpointKernel b t (fun _ ↦ 1))) ⊗ₘ freePinnedPathKernel b t := by
  let ν := (EndpointVolume b).withDensity (bridgeEndpointKernel b t (fun _ ↦ 1))
  let κ := freePinnedPathKernel b t
  let ξ := ν ⊗ₘ κ
  let φ (ω : ConfigurationPath b.particles b.side) := (pathEndpoints b ω, ω)
  have hφ : Measurable φ := (measurable_pathEndpoints b).prodMk measurable_id
  have hκ : IsMarkovKernel κ := freePinnedPathKernel_isMarkov b ht
  have hν : IsFiniteMeasure ν := by
    have h := weightedEndpointLaw_eq_withDensity b ht
      (measurable_const : Measurable (fun _ : ConfigurationPath b.particles b.side ↦ (1 : ℝ≥0∞)))
    change ((freePathLaw b.particles b.side t).withDensity 1).map (pathEndpoints b) = _ at h
    rw [withDensity_one] at h
    dsimp only [ν]
    rw [← h]
    infer_instance
  have hMap : ξ.map Prod.snd = freePathLaw b.particles b.side t := by
    change ξ.snd = _
    rw [Measure.snd_compProd, freePathLaw_eq_comp_freePinnedPathKernel b ht]
  have hEnds : ∀ᵐ p ∂ξ, pathEndpoints b p.2 = p.1 := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun ((measurable_pathEndpoints b).comp measurable_snd) measurable_fst)
    exact Filter.Eventually.of_forall (freePinnedPathLaw_endpoints_ae b t)
  calc
    _ = (ξ.map Prod.snd).map φ := by rw [hMap]
    _ = ξ.map (φ ∘ Prod.snd) := Measure.map_map hφ measurable_snd
    _ = ξ.map id := Measure.map_congr (hEnds.mono fun p h ↦ Prod.ext h rfl)
    _ = ξ := Measure.map_id

/-- The disintegration of the actual weighted path and endpoint law. A
path weight bounded by one supplies both the endpoint density and the
conditional weighted pinned law. -/
theorem weightedFreePathLaw_map_endpoints_path_eq_compProd (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    (hBound : ∀ ω, w ω ≤ 1) :
    ((freePathLaw b.particles b.side t).withDensity w).map (fun ω ↦ (pathEndpoints b ω, ω)) =
      ((EndpointVolume b).withDensity (bridgeEndpointKernel b t w)) ⊗ₘ
        weightedPinnedPathKernel b ht (hw.comp measurable_snd) := by
  let ν := (EndpointVolume b).withDensity (bridgeEndpointKernel b t (fun _ ↦ 1))
  let νw := (EndpointVolume b).withDensity (bridgeEndpointKernel b t w)
  let κ := freePinnedPathKernel b t
  let κw := weightedPinnedPathKernel b ht (hw.comp measurable_snd)
  let φ (ω : ConfigurationPath b.particles b.side) := (pathEndpoints b ω, ω)
  have hφ : MeasurePreserving φ (freePathLaw b.particles b.side t) (ν ⊗ₘ κ) :=
    ⟨(measurable_pathEndpoints b).prodMk measurable_id, freePathLaw_map_endpoints_path_eq_compProd b ht⟩
  have hκ : IsMarkovKernel κ := freePinnedPathKernel_isMarkov b ht
  have hκw : IsMarkovKernel κw := inferInstanceAs
    (IsMarkovKernel (weightedPinnedPathKernel b ht (hw.comp measurable_snd)))
  have hFinite (f : ConfigurationPath b.particles b.side → ℝ≥0∞) (hf : Measurable f)
      (hLe : ∀ ω, f ω ≤ 1) :
      IsFiniteMeasure ((EndpointVolume b).withDensity (bridgeEndpointKernel b t f)) := by
    obtain ⟨C, hC, hU⟩ := bridgeEndpointKernel_bounded b ht hLe
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono hU).trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top hC.lt_top (measure_lt_top _ _))
  have hν : IsFiniteMeasure ν := hFinite _ measurable_const (fun _ ↦ le_rfl)
  have hνw : IsFiniteMeasure νw := hFinite w hw hBound
  change ((freePathLaw b.particles b.side t).withDensity ((w ∘ Prod.snd) ∘ φ)).map φ = νw ⊗ₘ κw
  rw [map_withDensity_comp_of_preserving hφ (hw.comp measurable_snd)]
  ext S hS
  have hF : Measurable (S.indicator (w ∘ Prod.snd)) := (hw.comp measurable_snd).indicator hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.lintegral_compProd hF,
    Measure.compProd_apply hS]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_bridgeEndpointKernel b t measurable_const)
      hF.lintegral_kernel_prod_right',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_bridgeEndpointKernel b t hw)
      (Kernel.measurable_kernel_prodMk_left hS)]
  apply lintegral_congr
  intro p
  have hSlice : MeasurableSet (Prod.mk p ⁻¹' S) := measurable_prodMk_left hS
  have heq := congrArg (fun μ : Measure (ConfigurationPath b.particles b.side) ↦ μ (Prod.mk p ⁻¹' S))
    (bridgeEndpointKernel_smul_weightedPinnedPathKernel b ht (hw.comp measurable_snd)
      (fun a ↦ hBound a.2) p)
  simp only [Function.comp_apply, Measure.smul_apply, smul_eq_mul] at heq
  rw [withDensity_apply _ hSlice, ← lintegral_indicator hSlice] at heq
  exact heq.symm

end
end BoseEinstein
