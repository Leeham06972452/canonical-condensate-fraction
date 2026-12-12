import BoseEinstein.SparseProbeBufferedBathIntensity

/-! Endpoint bounds on the physical buffered bath kernel imply the required contact domination. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The two smearing functions at different bin endpoints can be tested
by the same sum of heat columns in the nonnegative removed-arc kernel. -/
theorem sparseProbeFreeRightLeftBuffer_le_sumColumn (b : Box) (δ : ℝ)
    (K : LabelledEndpoints b → ℝ≥0∞) (p : LabelledEndpoints b) :
    let H (x : Configuration b) := bridgeEndpointKernel b δ (fun _ ↦ 1) (p.1, x) +
      bridgeEndpointKernel b δ (fun _ ↦ 1) (p.2, x)
    sparseProbeFreeRightBuffer b δ (sparseProbeFreeLeftBuffer b δ K) p ≤
      ∫⁻ y, H y * ∫⁻ x, H x * K (x, y) := by
  intro H
  unfold sparseProbeFreeRightBuffer sparseProbeFreeLeftBuffer
  apply lintegral_mono
  intro y
  apply mul_le_mul' (le_add_self (a := bridgeEndpointKernel b δ (fun _ ↦ 1) (p.2, y)))
  apply lintegral_mono
  intro x
  exact mul_le_mul' (le_self_add (a := bridgeEndpointKernel b δ (fun _ ↦ 1) (p.1, x))) le_rfl

/-- A scalar bound for the normalized smeared endpoint kernel gives the
forward and backward free bath domination used by the contact estimate. -/
theorem sparseProbeBathIntensity_le_orientedFree_of_endpoint (b : Box) {m : ℕ}
    (hN : m + 1 = b.particles) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (q : ℝ≥0∞) (branch : Bool) (a d : Time) (ha₁ : (a : ℝ) < 1) (hd₀ : 0 < (d : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hRest : 0 < T.val⁻¹ - (δ + (sparseProbeBathBinDuration T a d + δ)))
    {D : Torus b.side → ℝ≥0∞} (hD : Measurable D) (A : ℝ≥0∞)
    (hKernel : ∀ p : LabelledEndpoints (b.withParticles 1),
      (q * (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹) *
        sparseProbeBufferedBathKernel b hN v T w (sparseProbeBathBinDuration T a d) δ p ≤
          A * (D (p.1 0) + D (p.2 0))) :
    let s := sparseProbeBathBinDuration T a d
    sparseProbeBathIntensity b v T w q branch a d ≤ A •
      (sparseProbeFreeBathLaw b.side s D false + sparseProbeFreeBathLaw b.side s D true) := by
  intro s
  let z := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
  let B := b.withParticles 1
  let H (η : ConfigurationPath 1 b.side) := sparseProbeBufferedBathKernel b hN v T w s δ (pathEndpoints B η)
  let J (η : ConfigurationPath 1 b.side) := D (η 0 0) + D (η 1 0)
  have hH : Measurable H := (measurable_sparseProbeBufferedBathKernel b hN v T hw s δ).comp (measurable_pathEndpoints B)
  have hD' (t : Time) : Measurable (fun η : ConfigurationPath 1 b.side ↦ D (η t 0)) :=
    hD.comp ((measurable_pi_apply 0).comp (continuous_eval_const t).measurable)
  have hJ : Measurable J := (hD' 0).add (hD' 1)
  refine (sparseProbeBathIntensity_le_bufferedKernel b hN v T hw hw₀ hC hZ q branch a d ha₁ hd₀ hδ hRest).trans ?_
  rw [sparseProbeFreeBathLaw_add_eq_withDensity b.side s hD]
  apply Measure.le_iff.mpr
  intro S hS
  change ((q * z) • (freePathLaw 1 b.side s).withDensity H) S ≤
    (A • (freePathLaw 1 b.side s).withDensity J) S
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS]
  rw [← lintegral_const_mul _ hH, ← lintegral_const_mul _ hJ]
  exact lintegral_mono (fun η ↦ hKernel (pathEndpoints B η))

end
end BoseEinstein
