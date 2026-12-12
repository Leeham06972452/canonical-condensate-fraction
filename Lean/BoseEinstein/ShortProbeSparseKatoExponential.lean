import BoseEinstein.ShortProbePinnedKatoExponential

/-! The sparse geometric first moment yields the normalized physical bridge exponential. -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

/-- The explicit sparse-cube Kato constant controls the full bridge
exponential, uniformly in both torus endpoints. -/
theorem lintegral_freePinnedPathLaw_exp_le_of_sparseAction (L : SideLength)
    {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ z, 0 ≤ f z) (hC : ∀ z, f z ≤ C)
    {r K d η : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d) (hη₀ : 0 ≤ η) (hη : η < 1)
    (M : ℝ≥0∞)
    (hMass : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, ENNReal.ofReal (f (katoTorusProjection L z)) ≤
        M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d))
    (hSmall : (ENNReal.ofReal C + bridgeKatoGaussianConstant * M) *
      ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) ≤ ENNReal.ofReal η)
    {t : ℝ} (ht : 0 < t) (htK : t ≤ 4 * K ^ 2) (e : LabelledEndpoints (⟨1, L⟩ : Box)) :
    (∫⁻ γ, ENNReal.ofReal (Real.exp (shortProbePinnedAction L t f γ)) ∂freePinnedPathLaw (⟨1, L⟩ : Box) t e) ≤
      ENNReal.ofReal (1 / (1 - η)) := by
  apply lintegral_freePinnedPathLaw_exp_of_action_bound L hf hf₀ hC hη₀ hη _ ht htK
  intro a ha haK e'
  simp_rw [ofReal_shortProbePinnedAction L ha.le hf hf₀ hC]
  exact (lintegral_freePinnedPathLaw_katoTorusPathAction_le L ha haK hr hK hd hf.ennreal_ofReal
    (ENNReal.ofReal C) M (fun z ↦ ENNReal.ofReal_le_ofReal (hC z)) hMass e').trans hSmall

/-- The geometric-series bound supplies the linear excess needed by the
thermal fraction argument for `η ≤ 1/2`. -/
theorem one_div_one_sub_le_one_add_two_mul {η : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) :
    1 / (1 - η) ≤ 1 + 2 * η := by
  apply (div_le_iff₀ (by linarith : 0 < 1 - η)).mpr
  nlinarith [mul_nonneg hη₀ (show 0 ≤ 1 - 2 * η by linarith)]

end
end BoseEinstein
