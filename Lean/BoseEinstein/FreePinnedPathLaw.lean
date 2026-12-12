import BoseEinstein.ClosedCycleInsertion
import BoseEinstein.VacancyGroupLaw

/-!
# Pinned path probabilities at fixed torus endpoints
-/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The bridge is measurable as a function of its winding and noise. -/
theorem measurable_loopBranchPath_fixedEndpoints (b : Box) (t : ℝ)
    (e : LabelledEndpoints b) : Measurable (loopBranchPath b t e) :=
  (continuous_bridgeTrajectory b t).measurable.comp
    ((((measurable_of_countable (windingDisplacement b e)).comp measurable_fst).prodMk
      measurable_snd).prodMk measurable_const)

/-- Free Brownian paths pinned at two labelled torus configurations,
with all winding classes included. -/
def freePinnedPathLaw (b : Box) (t : ℝ) (e : LabelledEndpoints b) :
    Measure (ConfigurationPath b.particles b.side) :=
  (bridgeEndpointKernel b t (fun _ ↦ 1) e)⁻¹ •
    (((loopBranchReference b).withDensity (freeLoopBranchWeight b t e)).map (loopBranchPath b t e))

set_option maxHeartbeats 850000 in
/-- Expectations under the pinned law are the endpoint kernel ratios. -/
theorem lintegral_freePinnedPathLaw (b : Box) (t : ℝ) (e : LabelledEndpoints b)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ ω, w ω ∂freePinnedPathLaw b t e =
      bridgeEndpointKernel b t w e / bridgeEndpointKernel b t (fun _ ↦ 1) e := by
  let P := loopBranchPath b t e
  let D := freeLoopBranchWeight b t e
  have hP := measurable_loopBranchPath_fixedEndpoints b t e
  have hD : Measurable D :=
    (measurable_of_countable (fun n ↦ displacementPDF b t (windingDisplacement b e n))).comp measurable_fst
  have hWP : Measurable (w ∘ P) := hw.comp hP
  rw [freePinnedPathLaw, lintegral_smul_measure, lintegral_map hw hP]
  change (bridgeEndpointKernel b t (fun _ ↦ 1) e)⁻¹ *
    (∫⁻ r, (w ∘ P) r ∂(loopBranchReference b).withDensity D) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hWP, ENNReal.div_eq_inv_mul]
  congr 1
  rw [lintegral_prod _ (hD.mul hWP).aemeasurable, lintegral_count]
  unfold bridgeEndpointKernel
  apply tsum_congr
  intro n
  let d := displacementPDF b t (windingDisplacement b e n)
  change (∫⁻ β, d * w (P (n, β)) ∂coordinateBridge b.particles) =
    d * ∫⁻ β, w (P (n, β)) ∂coordinateBridge b.particles
  exact lintegral_const_mul d (hWP.comp (measurable_const.prodMk measurable_id))

theorem freePinnedPathLaw_apply (b : Box) (t : ℝ) (e : LabelledEndpoints b)
    {E : Set (ConfigurationPath b.particles b.side)} (hE : MeasurableSet E) :
    freePinnedPathLaw b t e E =
      bridgeEndpointKernel b t (E.indicator (fun _ ↦ 1)) e / bridgeEndpointKernel b t (fun _ ↦ 1) e := by
  rw [← one_mul (freePinnedPathLaw b t e E), ← lintegral_indicator_const hE,
    lintegral_freePinnedPathLaw b t e (measurable_const.indicator hE)]

/-- Free endpoint densities are strictly positive and finite at positive times. -/
theorem freeEndpointKernel_pos_ne_top (b : Box) {t : ℝ} (ht : 0 < t) (e : LabelledEndpoints b) :
    0 < bridgeEndpointKernel b t (fun _ ↦ 1) e ∧ bridgeEndpointKernel b t (fun _ ↦ 1) e ≠ ∞ := by
  obtain ⟨C, hC, hBound⟩ := bridgeEndpointKernel_bounded b ht (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  refine ⟨?_, ((hBound e).trans_lt hC.lt_top).ne⟩
  let z := windingDisplacement b e 0
  have hD : 0 < displacementPDF b t z := by
    unfold displacementPDF
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun _ _ ↦
      (gaussianPDF_pos 0 (Real.toNNReal_pos.mpr (by positivity : 0 < 2 * t)).ne' _).ne'))
  refine hD.trans_le ?_
  have h := ENNReal.le_tsum (f := fun n : Direction b → ℤ ↦
    displacementPDF b t (windingDisplacement b e n) *
      bridgeWeightAverage b t (fun _ ↦ 1) e.1 (windingDisplacement b e n)) 0
  simpa only [bridgeEndpointKernel, bridgeWeightAverage, lintegral_const, measure_univ, mul_one, z] using h

theorem isProbabilityMeasure_freePinnedPathLaw (b : Box) {t : ℝ} (ht : 0 < t) (e : LabelledEndpoints b) :
    IsProbabilityMeasure (freePinnedPathLaw b t e) := by
  obtain ⟨hPos, hTop⟩ := freeEndpointKernel_pos_ne_top b ht e
  refine ⟨?_⟩
  rw [freePinnedPathLaw_apply b t e MeasurableSet.univ, indicator_univ, ENNReal.div_self hPos.ne' hTop]

set_option maxHeartbeats 1000000 in
/-- At fixed endpoints the unrestricted pinned paths on disjoint label
sets are independent, with the corresponding restricted endpoints. -/
theorem freePinnedPathLaw_split (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    {t : ℝ} (ht : 0 < t) (x : LabelledEndpoints b) :
    let F (ω : ConfigurationPath b.particles b.side) :=
      (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω, restrictConfigurationPath b (fun j ↦ e (.inr j)) ω)
    (freePinnedPathLaw b t x).map F =
      (freePinnedPathLaw (b.withParticles m) t (restrictEndpoints b (fun i ↦ e (.inl i)) x)).prod
        (freePinnedPathLaw (b.withParticles k) t (restrictEndpoints b (fun j ↦ e (.inr j)) x)) := by
  intro F
  let I (i : Fin m) := e (.inl i)
  let J (j : Fin k) := e (.inr j)
  let A := b.withParticles m
  let B := b.withParticles k
  let x₁ := restrictEndpoints b I x
  let x₂ := restrictEndpoints b J x
  let K₁ := bridgeEndpointKernel A t (fun _ ↦ 1) x₁
  let K₂ := bridgeEndpointKernel B t (fun _ ↦ 1) x₂
  have hF := ((continuous_restrictConfigurationPath b I).prodMk
    (continuous_restrictConfigurationPath b J)).measurable
  let _ := isProbabilityMeasure_freePinnedPathLaw A ht x₁
  let _ := isProbabilityMeasure_freePinnedPathLaw B ht x₂
  refine (Measure.prod_eq ?_).symm
  intro U V hU hV
  rw [Measure.map_apply hF (hU.prod hV), freePinnedPathLaw_apply b t x (hF (hU.prod hV)),
    freePinnedPathLaw_apply A t x₁ hU, freePinnedPathLaw_apply B t x₂ hV]
  let u := U.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let v := V.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hInd : (F ⁻¹' (U ×ˢ V)).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
      fun ω ↦ u (restrictConfigurationPath b I ω) * v (restrictConfigurationPath b J ω) := by
    classical
    funext ω
    by_cases h₁ : (F ω).1 ∈ U <;> by_cases h₂ : (F ω).2 ∈ V <;>
      simp only [F, I, J] at h₁ h₂ ⊢ <;>
      simp [u, v, h₁, h₂]
  have hOne := bridgeEndpointKernel_split b e t x (w₁ := fun _ ↦ 1) (w₂ := fun _ ↦ 1)
    measurable_const measurable_const
  simp only [mul_one] at hOne
  rw [hInd, bridgeEndpointKernel_split b e t x (measurable_const.indicator hU)
    (measurable_const.indicator hV), hOne]
  obtain ⟨h₁, h₂⟩ := freeEndpointKernel_pos_ne_top A ht x₁
  have hInv : (K₁ * K₂)⁻¹ = K₁⁻¹ * K₂⁻¹ := ENNReal.mul_inv (Or.inl h₁.ne') (Or.inl h₂)
  change (bridgeEndpointKernel A t u x₁ * bridgeEndpointKernel B t v x₂) / (K₁ * K₂) =
    bridgeEndpointKernel A t u x₁ / K₁ * (bridgeEndpointKernel B t v x₂ / K₂)
  simp only [div_eq_mul_inv, hInv]
  ac_rfl

/-- Conditioning a pinned group on acceptance can only increase the
fraction of bridge mass assigned to accepted vacant paths. -/
theorem groupVacancyProbability_ge_of_bridgeEndpointKernel_le (b : Box) {t : ℝ}
    (ht : 0 < t) (e : LabelledEndpoints b) (A U : Set (ConfigurationPath b.particles b.side))
    (hA : MeasurableSet A) (hU : MeasurableSet U) {p : ℝ≥0∞} (hp : 0 < p)
    (h : p * bridgeEndpointKernel b t (fun _ ↦ 1) e ≤
      bridgeEndpointKernel b t ((A ∩ U).indicator (fun _ ↦ 1)) e) :
    p.toReal ≤ groupVacancyProbability (freePinnedPathLaw b t e) A U := by
  let μ := freePinnedPathLaw b t e
  let _ := isProbabilityMeasure_freePinnedPathLaw b ht e
  obtain ⟨hPos, hTop⟩ := freeEndpointKernel_pos_ne_top b ht e
  have hM : p ≤ μ (A ∩ U) := by
    rw [freePinnedPathLaw_apply b t e (hA.inter hU)]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hPos.ne') (Or.inl hTop)).mpr h
  have hA₀ : 0 < μ A := (hp.trans_le hM).trans_le (measure_mono inter_subset_left)
  have hA₁ : (μ A).toReal ≤ 1 := by
    have h := (measure_mono (subset_univ A) : μ A ≤ μ univ).trans_eq measure_univ
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
  exact (ENNReal.toReal_mono (measure_ne_top μ _) hM).trans
    (le_div_self ENNReal.toReal_nonneg (ENNReal.toReal_pos hA₀.ne' (measure_ne_top μ _)) hA₁)

end
end BoseEinstein
