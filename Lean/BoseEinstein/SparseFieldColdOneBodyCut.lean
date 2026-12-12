import BoseEinstein.SparseFieldColdMarkedCut
import BoseEinstein.CanonicalCloseProbeThinBridge

/-! # The singleton density test at a physical tilted cut -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodOneParticleFieldKernel from BoseEinstein.SparseFieldWholePeriodRemoval

noncomputable section

private theorem canonicalStaticFieldEndpointDensity_relabel_negOne (b : Box)
    (v : Interaction) (T : Temperature) (w : Torus b.side → ℝ)
    (τ : Equiv.Perm (Fin b.particles)) (X Y : Configuration b) :
    canonicalStaticFieldEndpointDensity b v T w (-1) (relabelConfiguration b τ X, relabelConfiguration b τ Y) =
      canonicalStaticFieldEndpointDensity b v T w (-1) (X, Y) := by
  let t := T.val⁻¹ / 2
  let K := wholePeriodInteractingFieldKernel b v t w
  have hScale : (-1 : ℝ) / T.val / 2 = -t := by
    simp only [t, neg_div, one_div]
  let P := Equiv.Perm (Fin b.particles)
  let e : P ≃ P := (Equiv.mulLeft τ).trans (Equiv.mulRight τ⁻¹)
  have hReindex (σ : P) : relabelConfiguration b σ (relabelConfiguration b τ Y) =
      relabelConfiguration b τ (relabelConfiguration b (e σ) Y) := by
    have hE : e σ = (τ * σ) * τ⁻¹ := rfl
    have hPT : e σ * τ = τ * σ := by rw [hE, mul_assoc, inv_mul_cancel, mul_one]
    funext i
    simp only [relabelConfiguration_apply, ← Equiv.Perm.mul_apply, hPT]
  simp only [canonicalStaticFieldEndpointDensity, hScale]
  change _ * (_ * ∑ σ : P, K (relabelConfiguration b τ X, relabelConfiguration b τ Y) *
    K (relabelConfiguration b τ X, relabelConfiguration b σ (relabelConfiguration b τ Y))) =
      _ * (_ * ∑ σ : P, K (X, Y) * K (X, relabelConfiguration b σ Y))
  congr 2
  calc
    _ = ∑ σ : P, K (X, Y) * K (X, relabelConfiguration b (e σ) Y) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hReindex]
      unfold K
      rw [wholePeriodInteractingFieldKernel_relabel b v t w,
        wholePeriodInteractingFieldKernel_relabel b v t w]
    _ = _ := Equiv.sum_comp e (fun σ ↦ K (X, Y) * K (X, relabelConfiguration b σ Y))

private theorem canonicalStaticFieldCutConfigurationDensity_relabel_negOne (b : Box)
    (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    (τ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    canonicalStaticFieldCutConfigurationDensity b v T w (-1) (relabelConfiguration b τ X) =
      canonicalStaticFieldCutConfigurationDensity b v T w (-1) X := by
  let F (Y : Configuration b) :=
    canonicalStaticFieldEndpointDensity b v T w (-1) (relabelConfiguration b τ X, Y)
  have hF : Measurable F := (measurable_canonicalStaticFieldEndpointDensity b v T hw (-1)).comp
    (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ Y, F (relabelConfiguration b τ Y) :=
      ((measurePreserving_relabelConfiguration b τ).lintegral_comp hF).symm
    _ = _ := lintegral_congr (canonicalStaticFieldEndpointDensity_relabel_negOne b v T w τ X)

set_option maxHeartbeats 1500000 in
/-- Each particle coordinate gives the same tilted density test. Summing
these tests therefore contributes precisely the number of particles. -/
theorem lintegral_canonicalStaticFieldTiltedCut_oneBody_eq_mul_root
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (root : Fin b.particles) {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x * canonicalStaticFieldCutOneBodyDensity b v T w (-1) x) =
      (b.particles : ℝ≥0∞) *
        (∫⁻ p, f (p.2.1.1 root) ∂canonicalStaticFieldTiltedLaw b v T w (-1)) := by
  let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
  let D := canonicalStaticFieldCutConfigurationDensity b v T w (-1)
  have hD : Measurable D := measurable_canonicalStaticFieldCutConfigurationDensity b v T hw (-1)
  have hTest (i : Fin b.particles) : Measurable (fun X : Configuration b ↦ f (X i)) :=
    hf.comp (measurable_pi_apply i)
  have hEval (i : Fin b.particles) :
      (∫⁻ p, f (p.2.1.1 i) ∂μ) = ∫⁻ X : Configuration b, D X * f (X i) := by
    rw [← lintegral_map (hTest i) (measurable_snd.fst.fst :
      Measurable (fun p : CanonicalLoopSample b ↦ p.2.1.1)),
      map_canonicalStaticFieldTiltedLaw_cut_configuration b v T hw hC hZ (-1),
      lintegral_withDensity_eq_lintegral_mul _ hD (hTest i)]
    rfl
  classical
  have hRoot (i : Fin b.particles) : (∫⁻ p, f (p.2.1.1 i) ∂μ) = ∫⁻ p, f (p.2.1.1 root) ∂μ := by
    rw [hEval i, hEval root]
    let σ := Equiv.swap root i
    calc
      _ = ∫⁻ X : Configuration b, D (relabelConfiguration b σ X) * f (X (σ root)) := by
        apply lintegral_congr
        intro X
        dsimp only [D]
        rw [canonicalStaticFieldCutConfigurationDensity_relabel_negOne b v T hw,
          show σ root = i from Equiv.swap_apply_left _ _]
      _ = _ := by
        simpa only [Pi.mul_apply, relabelConfiguration_apply] using
          (measurePreserving_relabelConfiguration b σ).lintegral_comp (hD.mul (hTest root))
  have hOneBody : Measurable (canonicalStaticFieldCutOneBodyDensity b v T w (-1)) :=
    Finset.measurable_fun_sum _ fun j _ ↦
      (hD.comp (splitRootConfiguration b j).symm.measurable).lintegral_prod_right'
  let ν := ∑ i : Fin b.particles, μ.map (fun p ↦ p.2.1.1 i)
  calc
    _ = ∫⁻ x, f x ∂ν := by
      dsimp only [ν, μ]
      rw [map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hw hC hZ (-1)]
      simpa only [Pi.mul_apply, mul_comm] using
        (lintegral_withDensity_eq_lintegral_mul _ hOneBody hf).symm
    _ = ∑ i : Fin b.particles, ∫⁻ p, f (p.2.1.1 i) ∂μ := by
      rw [lintegral_finsetSum_measure]
      exact Finset.sum_congr rfl fun i _ ↦
        lintegral_map hf ((measurable_pi_apply i).comp measurable_snd.fst.fst)
    _ = _ := by simp only [hRoot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]

end
end BoseEinstein
