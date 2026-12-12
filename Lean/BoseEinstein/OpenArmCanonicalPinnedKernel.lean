import BoseEinstein.PinnedPathEndpointSupport
import BoseEinstein.OpenArmEndpointProduct

/-! # Canonical pinned trajectories as endpoint kernels

The winding-resolved pinned path probabilities define a measurable kernel
in the two endpoint configurations. At positive time a measurable
one-arm weight gives a normalized pinned law wherever its moment is
positive and finite. The same law gives the individual inputs of the
independent arm model.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The existing free torus pinned law, now measurable in its endpoints. -/
def freePinnedPathKernel (b : Box) (t : ℝ) :
    Kernel (LabelledEndpoints b) (ConfigurationPath b.particles b.side) where
  toFun := freePinnedPathLaw b t
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [freePinnedPathLaw_apply b t _ hs]
    exact (measurable_bridgeEndpointKernel b t (measurable_const.indicator hs)).div
      (measurable_bridgeEndpointKernel b t measurable_const)

theorem freePinnedPathKernel_isMarkov (b : Box) {t : ℝ} (ht : 0 < t) :
    IsMarkovKernel (freePinnedPathKernel b t) where
  isProbabilityMeasure p := isProbabilityMeasure_freePinnedPathLaw b ht p

/-- The conditional mean of the one-arm weight under the free pinned law. -/
def pinnedPathWeightMean (b : Box) (t : ℝ)
    (w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞)
    (p : LabelledEndpoints b) : ℝ≥0∞ :=
  ∫⁻ ω, w (p, ω) ∂freePinnedPathLaw b t p

theorem measurable_pinnedPathWeightMean (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hw : Measurable w) : Measurable (pinnedPathWeightMean b t w) := by
  have := freePinnedPathKernel_isMarkov b ht
  exact hw.lintegral_kernel_prod_right' (κ := freePinnedPathKernel b t)

theorem pinnedPathWeightMean_eq_bridgeKernel_ratio (b : Box) (t : ℝ)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hw : Measurable w) (p : LabelledEndpoints b) :
    pinnedPathWeightMean b t w p =
      bridgeEndpointKernel b t (fun ω ↦ w (p, ω)) p / bridgeEndpointKernel b t (fun _ ↦ 1) p :=
  lintegral_freePinnedPathLaw b t p (hw.comp measurable_prodMk_left)

private theorem measurableSet_validPinnedPathWeight (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    MeasurableSet {p | pinnedPathWeightMean b t w p ≠ 0 ∧ pinnedPathWeightMean b t w p ≠ ∞} := by
  have hm := measurable_pinnedPathWeightMean b ht hw
  exact (measurableSet_eq_fun hm measurable_const).compl.inter
    (measurableSet_eq_fun hm measurable_const).compl

private theorem measurable_normalizedPinnedPathWeight (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun a : LabelledEndpoints b × ConfigurationPath b.particles b.side ↦
      (pinnedPathWeightMean b t w a.1)⁻¹ * w a) :=
  ((measurable_pinnedPathWeightMean b ht hw).inv.comp measurable_fst).mul hw

/-- Weight and normalize the canonical pinned law. At endpoints with
zero or infinite weight integral use the free pinned law to make a
Markov kernel defined on every endpoint pair. -/
def weightedPinnedPathKernel (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    Kernel (LabelledEndpoints b) (ConfigurationPath b.particles b.side) :=
  have := freePinnedPathKernel_isMarkov b ht
  Kernel.piecewise (measurableSet_validPinnedPathWeight b ht hw)
    ((freePinnedPathKernel b t).withDensity (fun p ω ↦ (pinnedPathWeightMean b t w p)⁻¹ * w (p, ω)))
    (freePinnedPathKernel b t)

theorem weightedPinnedPathKernel_apply (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hw : Measurable w) (p : LabelledEndpoints b)
    (h₀ : pinnedPathWeightMean b t w p ≠ 0) (hTop : pinnedPathWeightMean b t w p ≠ ∞) :
    weightedPinnedPathKernel b ht hw p =
      (pinnedPathWeightMean b t w p)⁻¹ •
        (freePinnedPathLaw b t p).withDensity (fun ω ↦ w (p, ω)) := by
  have := freePinnedPathKernel_isMarkov b ht
  unfold weightedPinnedPathKernel
  have hp : p ∈ {a | pinnedPathWeightMean b t w a ≠ 0 ∧ pinnedPathWeightMean b t w a ≠ ∞} :=
    ⟨h₀, hTop⟩
  rw [Kernel.piecewise_apply, ite_eq_left hp,
    Kernel.withDensity_apply _ (measurable_normalizedPinnedPathWeight b ht hw)]
  exact withDensity_smul _ (hw.comp measurable_prodMk_left)

instance weightedPinnedPathKernel_isMarkov (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hw : Measurable w) : IsMarkovKernel (weightedPinnedPathKernel b ht hw) where
  isProbabilityMeasure p := by
    have hFree := isProbabilityMeasure_freePinnedPathLaw b ht p
    by_cases h : p ∈ {a | pinnedPathWeightMean b t w a ≠ 0 ∧ pinnedPathWeightMean b t w a ≠ ∞}
    · obtain ⟨h₀, hTop⟩ := h
      refine ⟨?_⟩
      rw [weightedPinnedPathKernel_apply b ht hw p h₀ hTop, Measure.smul_apply, smul_eq_mul,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← pinnedPathWeightMean, ENNReal.inv_mul_cancel h₀ hTop]
    · unfold weightedPinnedPathKernel
      rw [Kernel.piecewise_apply, ite_eq_right h]
      exact hFree

/-- Endpoint support survives the one-arm weighting. -/
theorem weightedPinnedPathKernel_endpoints_ae (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hw : Measurable w) (p : LabelledEndpoints b) :
    ∀ᵐ ω ∂weightedPinnedPathKernel b ht hw p, pathEndpoints b ω = p := by
  have hSupport := freePinnedPathLaw_endpoints_ae b t p
  by_cases h : p ∈ {a | pinnedPathWeightMean b t w a ≠ 0 ∧ pinnedPathWeightMean b t w a ≠ ∞}
  · obtain ⟨h₀, hTop⟩ := h
    rw [weightedPinnedPathKernel_apply b ht hw p h₀ hTop]
    exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_le hSupport
  · unfold weightedPinnedPathKernel
    rw [Kernel.piecewise_apply, ite_eq_right h]
    exact hSupport

/-- The unnormalized canonical endpoint factor is the product of the
free endpoint density and the mean one-arm weight. -/
theorem bridgeEndpointKernel_eq_mul_pinnedPathWeightMean (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hw : Measurable w) (p : LabelledEndpoints b) :
    bridgeEndpointKernel b t (fun ω ↦ w (p, ω)) p =
      bridgeEndpointKernel b t (fun _ ↦ 1) p * pinnedPathWeightMean b t w p := by
  obtain ⟨hPos, hTop⟩ := freeEndpointKernel_pos_ne_top b ht p
  rw [pinnedPathWeightMean_eq_bridgeKernel_ratio b t hw, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hPos.ne' hTop, one_mul]

/-- With positive finite mean, integration under the weighted canonical
bridge is the normalized weighted expectation under the free bridge. -/
theorem lintegral_weightedPinnedPathKernel (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hw : Measurable w) (p : LabelledEndpoints b)
    (h₀ : pinnedPathWeightMean b t w p ≠ 0) (hTop : pinnedPathWeightMean b t w p ≠ ∞)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂weightedPinnedPathKernel b ht hw p) =
      (∫⁻ ω, w (p, ω) * f ω ∂freePinnedPathLaw b t p) / pinnedPathWeightMean b t w p := by
  have hW : Measurable (fun ω ↦ w (p, ω)) := hw.comp measurable_prodMk_left
  rw [weightedPinnedPathKernel_apply b ht hw p h₀ hTop, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hW hf, ENNReal.div_eq_inv_mul, smul_eq_mul]
  rfl

/-- Multiplying a weighted pinned probability by its endpoint density
recovers the unnormalized weighted bridge, including zero-weight endpoints. -/
theorem bridgeEndpointKernel_smul_weightedPinnedPathKernel (b : Box) {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints b × ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    (hBound : ∀ a, w a ≤ 1) (p : LabelledEndpoints b) :
    bridgeEndpointKernel b t (fun ω ↦ w (p, ω)) p • weightedPinnedPathKernel b ht hw p =
      bridgeEndpointKernel b t (fun _ ↦ 1) p •
        (freePinnedPathLaw b t p).withDensity (fun ω ↦ w (p, ω)) := by
  let A := pinnedPathWeightMean b t w p
  let μ := freePinnedPathLaw b t p
  have hProb : IsProbabilityMeasure μ := isProbabilityMeasure_freePinnedPathLaw b ht p
  have hA : A ≤ 1 := by
    change (∫⁻ ω, w (p, ω) ∂μ) ≤ 1
    calc
      _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono (fun ω ↦ hBound (p, ω))
      _ = 1 := by simp
  rw [bridgeEndpointKernel_eq_mul_pinnedPathWeightMean b ht hw p]
  by_cases hA₀ : A = 0
  · have hZero : (μ.withDensity (fun ω ↦ w (p, ω))) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hA₀
    change (bridgeEndpointKernel b t (fun _ ↦ 1) p * A) • _ = _ • μ.withDensity _
    rw [hA₀, mul_zero, zero_smul, hZero, smul_zero]
  · have hATop : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA
    rw [weightedPinnedPathKernel_apply b ht hw p hA₀ hATop, smul_smul, mul_assoc,
      ENNReal.mul_inv_cancel hA₀ hATop, mul_one]

/-- An incoming arm runs from its fixed anchor to the variable mark. An
outgoing arm runs from the mark to its fixed anchor. -/
def canonicalArmEndpoints (L : SideLength) (anchor : Torus L) (incoming : Bool)
    (x : Torus L) : LabelledEndpoints ⟨1, L⟩ :=
  if incoming then (fun _ ↦ anchor, fun _ ↦ x) else (fun _ ↦ x, fun _ ↦ anchor)

theorem measurable_canonicalArmEndpoints (L : SideLength) (anchor : Torus L) (incoming : Bool) :
    Measurable (canonicalArmEndpoints L anchor incoming) := by
  cases incoming
  · exact (measurable_pi_iff.mpr (fun _ ↦ measurable_id)).prodMk measurable_const
  · exact measurable_const.prodMk (measurable_pi_iff.mpr (fun _ ↦ measurable_id))

/-- A canonical one-particle arm with its fixed anchor and free mark
coordinate. The arm weight may depend jointly on the endpoints and path. -/
def canonicalOneArmPathKernel (L : SideLength) {t : ℝ} (ht : 0 < t)
    (anchor : Torus L) (incoming : Bool)
    {w : LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) :
    Kernel (Torus L) (ConfigurationPath 1 L) :=
  (weightedPinnedPathKernel ⟨1, L⟩ ht hw).comap
    (canonicalArmEndpoints L anchor incoming) (measurable_canonicalArmEndpoints L anchor incoming)

instance canonicalOneArmPathKernel_isMarkov (L : SideLength) {t : ℝ} (ht : 0 < t)
    (anchor : Torus L) (incoming : Bool)
    {w : LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) :
    IsMarkovKernel (canonicalOneArmPathKernel L ht anchor incoming hw) where
  isProbabilityMeasure x := by
    rw [canonicalOneArmPathKernel, Kernel.comap_apply]
    exact (weightedPinnedPathKernel_isMarkov ⟨1, L⟩ ht hw).isProbabilityMeasure _

/-- Canonical arms with potentially different durations, fixed anchors,
orientations and individual weights supply the actual product path
law used by the endpoint model. -/
def OpenArmEndpointModel.ofCanonicalPinnedArms {I V E : Type*} [Fintype V] [DecidableEq V]
    (L : SideLength) (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ v, 0 < duration v)
    (w : V → LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L → ℝ≥0∞)
    (hw : ∀ v, Measurable (w v)) (ends : E → Finset V) (edges : Finset E)
    (d : (e : E) → (ends e → ConfigurationPath 1 L) → ℝ)
    (hd : ∀ e, Measurable (d e)) (h₀ : ∀ e a, 0 ≤ d e a) (h₁ : ∀ e a, d e a ≤ 1) :
    OpenArmEndpointModel I (Torus L) V E (fun _ ↦ ConfigurationPath 1 L) :=
  OpenArmEndpointModel.ofIndividualKernels pair
    (fun v ↦ canonicalOneArmPathKernel L (ht v) (anchor v) (incoming v) (hw v))
    ends edges d hd h₀ h₁

end
end BoseEinstein
