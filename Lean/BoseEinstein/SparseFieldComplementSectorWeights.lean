import BoseEinstein.SparseFieldColdTiltedSpectral

/-! # Exact compensation of a constant field in the sector weights -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- Attractive and repulsive-complement partition ratios differ by
one constant, independent of the sector, after the chemical potential shifts. -/
theorem staticFieldSectorRatio_complement_shift (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (μ : ℝ) (j : ℕ) :
    staticFieldSectorRatio b v T f 1 (μ - C) j = Real.exp (C * b.particles / T.val) *
      staticFieldSectorRatio b v T (fun x ↦ C - f x) (-1) μ j := by
  unfold staticFieldSectorRatio
  rw [canonicalStaticFieldLoopMeasure_attractive_eq_complement (b.withParticles j) v T hf hf₀ hfC,
    Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change Real.exp ((μ - C) * ((j : ℝ) - b.particles) / T.val) *
      (Real.exp (C * j / T.val) * _) / _ = _
  have hExp : Real.exp ((μ - C) * ((j : ℝ) - b.particles) / T.val) * Real.exp (C * j / T.val) =
      Real.exp (C * b.particles / T.val) * Real.exp (μ * ((j : ℝ) - b.particles) / T.val) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hExp]
  ring

/-- The maximal ratio has the same constant compensation. -/
theorem staticFieldMaxSectorRatio_complement_shift (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (μ : ℝ) :
    staticFieldMaxSectorRatio b v T f 1 (μ - C) = Real.exp (C * b.particles / T.val) *
      staticFieldMaxSectorRatio b v T (fun x ↦ C - f x) (-1) μ := by
  obtain ⟨j, hj⟩ := exists_staticFieldActiveSector b v T f 1 (μ - C)
  obtain ⟨k, hk⟩ := exists_staticFieldActiveSector b v T (fun x ↦ C - f x) (-1) μ
  apply le_antisymm
  · rw [hj, staticFieldSectorRatio_complement_shift b v T hf hf₀ hfC μ j.val]
    exact mul_le_mul_of_nonneg_left
      (staticFieldSectorRatio_le_max b v T (fun x ↦ C - f x) (-1) μ j) (Real.exp_nonneg _)
  · rw [hk, ← staticFieldSectorRatio_complement_shift b v T hf hf₀ hfC μ k.val]
    exact staticFieldSectorRatio_le_max b v T f 1 (μ - C) k

/-- The normalized physical sector weight is unchanged by that compensation,
including on zero-partition sectors. -/
theorem staticFieldSectorWeight_complement_shift (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (μ : ℝ) (j : Fin (b.particles + 1)) :
    staticFieldSectorWeight b v T f 1 (μ - C) j =
      staticFieldSectorWeight b v T (fun x ↦ C - f x) (-1) μ j := by
  unfold staticFieldSectorWeight
  rw [staticFieldSectorRatio_complement_shift b v T hf hf₀ hfC μ j.val,
    staticFieldMaxSectorRatio_complement_shift b v T hf hf₀ hfC μ,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Adding a constant to every particle's potential preserves the
normalized one-body density in each actual sector. -/
theorem ae_canonicalStaticFieldCutOneBodyDensity_complement (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    canonicalStaticFieldCutOneBodyDensity b v T (fun x ↦ C - f x) (-1) =ᵐ[volume]
      canonicalStaticFieldCutOneBodyDensity b v T f 1 := by
  let w (x : Torus b.side) := C - f x
  have hw : Measurable w := measurable_const.sub hf
  have hfc (x : Torus b.side) : |f x| ≤ C := by rw [abs_of_nonneg (hf₀ x)]; exact hfC x
  have hwc (x : Torus b.side) : |w x| ≤ C := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hfC x))]
    exact sub_le_self _ (hf₀ x)
  have hMeas {g : Torus b.side → ℝ} (hg : Measurable g) (s : ℝ) :
      Measurable (canonicalStaticFieldCutOneBodyDensity b v T g s) :=
    Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hg s).comp
        (splitRootConfiguration b j).symm.measurable).lintegral_prod_right'
  apply (withDensity_eq_iff_of_sigmaFinite (hMeas hw (-1)).aemeasurable (hMeas hf 1).aemeasurable).mp
  rw [← map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hw hwc hZ (-1),
    ← map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hfc hZ 1]
  have h := canonicalStaticFieldTiltedLaw_complement b v T hf hf₀ hfC
  change canonicalStaticFieldTiltedLaw b v T w (-1) = _ at h
  rw [h]

end
end BoseEinstein
