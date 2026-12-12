import BoseEinstein.SubperiodPinnedPathSplit
import BoseEinstein.WindingFibre

/-!
# Periodizing a subperiod cut

The midpoint and winding of the first piece parametrize its Euclidean
displacement. At each fixed first displacement, the original winding
and the winding of the second piece determine one another.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem displaceConfiguration_add_subperiod (b : Box) (X : Configuration b)
    (z d : ConfigurationDisplacement b) :
    displaceConfiguration b X (d + z) = displaceConfiguration b (displaceConfiguration b X d) z := by
  ext i j
  change X i j + (((d (i, j) + z (i, j)) : ℝ) : AddCircle b.side.val) =
    (X i j + (d (i, j) : AddCircle b.side.val)) + (z (i, j) : AddCircle b.side.val)
  rw [AddCircle.coe_add, add_assoc]

/-- For fixed displacement to the midpoint, subtraction bijects original
windings with the remaining windings from the midpoint to the end. -/
theorem exists_subperiodWindingEquiv (b : Box) (X Y Z : Configuration b)
    (d : ConfigurationDisplacement b) (hd : displaceConfiguration b X d = Y) :
    ∃ E : (Direction b → ℤ) ≃ (Direction b → ℤ), ∀ n,
      windingDisplacement b (X, Z) n - d = windingDisplacement b (Y, Z) (E n) := by
  have hRight (n : Direction b → ℤ) :
      displaceConfiguration b Y (windingDisplacement b (X, Z) n - d) = Z := by
    rw [← hd, ← displaceConfiguration_add_subperiod, add_comm, sub_add_cancel]
    exact displaceConfiguration_windingDisplacement b (X, Z) n
  choose e he _ using fun n ↦ existsUnique_windingDisplacement b (Y, Z) _ (hRight n)
  have heInj : Function.Injective e := by
    intro n m h
    apply windingDisplacement_injective b (X, Z)
    have hDiff : windingDisplacement b (X, Z) n - d = windingDisplacement b (X, Z) m - d := by
      rw [← he n, ← he m, h]
    exact sub_left_injective hDiff
  have heSurj : Function.Surjective e := by
    intro nr
    have hZ : displaceConfiguration b X (d + windingDisplacement b (Y, Z) nr) = Z := by
      rw [displaceConfiguration_add_subperiod, hd]
      exact displaceConfiguration_windingDisplacement b (Y, Z) nr
    obtain ⟨n, hn, _⟩ := existsUnique_windingDisplacement b (X, Z) _ hZ
    refine ⟨n, windingDisplacement_injective b (Y, Z) ?_⟩
    rw [he n, hn, add_comm, add_sub_cancel_right]
  exact ⟨Equiv.ofBijective e ⟨heInj, heSurj⟩, fun n ↦ (he n).symm⟩

private def pinnedWindingMeasure (b : Box) (t : ℝ) (e : LabelledEndpoints b)
    (n : Direction b → ℤ) : Measure (ConfigurationPath b.particles b.side) :=
  displacementPDF b t (windingDisplacement b e n) •
    (coordinateBridge b.particles).map (fun β ↦ loopBranchPath b t e (n, β))

private theorem measurable_loopBranchPath_atWinding (b : Box) (t : ℝ) (e : LabelledEndpoints b)
    (n : Direction b → ℤ) : Measurable (fun β ↦ loopBranchPath b t e (n, β)) :=
  (measurable_loopBranchPath_fixedEndpoints b t e).comp (measurable_const.prodMk measurable_id)

private theorem pinnedWindingMeasure_finite (b : Box) (t : ℝ) (e : LabelledEndpoints b)
    (n : Direction b → ℤ) : IsFiniteMeasure (pinnedWindingMeasure b t e n) := by
  constructor
  rw [pinnedWindingMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_loopBranchPath_atWinding b t e n) MeasurableSet.univ,
    preimage_univ, measure_univ, mul_one]
  exact (ENNReal.prod_ne_top (fun _ _ ↦ gaussianPDF_ne_top)).lt_top

private theorem sum_pinnedWindingMeasure (b : Box) {t : ℝ} (ht : 0 < t) (e : LabelledEndpoints b) :
    Measure.sum (pinnedWindingMeasure b t e) =
      bridgeEndpointKernel b t (fun _ ↦ 1) e • freePinnedPathLaw b t e := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  obtain ⟨hK, hKTop⟩ := freeEndpointKernel_pos_ne_top b ht e
  rw [lintegral_sum_measure, lintegral_smul_measure, lintegral_freePinnedPathLaw b t e hf,
    smul_eq_mul, ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hK.ne' hKTop, one_mul]
  unfold bridgeEndpointKernel bridgeWeightAverage
  apply tsum_congr
  intro n
  rw [pinnedWindingMeasure, lintegral_smul_measure, lintegral_map hf (measurable_loopBranchPath_atWinding b t e n)]
  rfl

private theorem lintegral_pinnedPair_eq_sum (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e₁ e₂ : LabelledEndpoints b) {f : ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    let K (t : ℝ) := bridgeEndpointKernel b t (fun _ ↦ 1)
    let ν := coordinateBridge b.particles
    (K l e₁ * K r e₂) *
        (∫⁻ p, f p ∂(freePinnedPathLaw b l e₁).prod (freePinnedPathLaw b r e₂)) =
      ∑' m, ∑' n,
        (displacementPDF b l (windingDisplacement b e₁ m) *
          displacementPDF b r (windingDisplacement b e₂ n)) *
        ∫⁻ β, f (loopBranchPath b l e₁ (m, β.1), loopBranchPath b r e₂ (n, β.2)) ∂(ν.prod ν) := by
  intro K ν
  let μ₁ := pinnedWindingMeasure b l e₁
  let μ₂ := pinnedWindingMeasure b r e₂
  have (n : Direction b → ℤ) : IsFiniteMeasure (μ₂ n) := pinnedWindingMeasure_finite b r e₂ n
  have : IsProbabilityMeasure (freePinnedPathLaw b r e₂) := isProbabilityMeasure_freePinnedPathLaw b hr e₂
  calc
    _ = ∫⁻ p, f p ∂(Measure.sum μ₁).prod (Measure.sum μ₂) := by
      rw [sum_pinnedWindingMeasure b hl e₁, sum_pinnedWindingMeasure b hr e₂,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure]
      rfl
    _ = ∑' m, ∑' n, ∫⁻ p, f p ∂(μ₁ m).prod (μ₂ n) := by
      rw [Measure.prod_sum, lintegral_sum_measure]
      exact ENNReal.tsum_prod (f := fun m n ↦ ∫⁻ p, f p ∂(μ₁ m).prod (μ₂ n))
    _ = _ := by
      apply tsum_congr
      intro m
      apply tsum_congr
      intro n
      let A (β : CoordinatePaths b.particles) := loopBranchPath b l e₁ (m, β)
      let B (β : CoordinatePaths b.particles) := loopBranchPath b r e₂ (n, β)
      have hA : Measurable A := measurable_loopBranchPath_atWinding b l e₁ m
      have hB : Measurable B := measurable_loopBranchPath_atWinding b r e₂ n
      change (∫⁻ p, f p ∂((displacementPDF b l (windingDisplacement b e₁ m)) • ν.map A).prod
        ((displacementPDF b r (windingDisplacement b e₂ n)) • ν.map B)) = _
      have : IsProbabilityMeasure (ν.map B) :=
        (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure,
        Measure.map_prod_map _ _ hA hB, lintegral_map hf (hA.prodMap hB)]
      rfl

/-- The full unnormalized torus cut law. At fixed midpoint the two
pieces have the product of their physical pinned torus path laws. -/
theorem freePinnedPathLaw_subperiodCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e : LabelledEndpoints b) {f : SubperiodCutPaths b → ℝ≥0∞} (hf : Measurable f) :
    let K (t : ℝ) := bridgeEndpointKernel b t (fun _ ↦ 1)
    let u := subperiodCutTime l r hl hr
    K (l + r) e * (∫⁻ ω, f (subperiodCutPaths b u ω) ∂freePinnedPathLaw b (l + r) e) =
      ∫⁻ Y, (K l (e.1, Y) * K r (Y, e.2)) *
        ∫⁻ p, f (Y, p) ∂(freePinnedPathLaw b l (e.1, Y)).prod (freePinnedPathLaw b r (Y, e.2)) := by
  intro K u
  let t := l + r
  let Z := windingDisplacement b e
  let ν := coordinateBridge b.particles
  let G (n : Direction b → ℤ) (d : ConfigurationDisplacement b) :=
    (displacementPDF b l d * displacementPDF b r (Z n - d)) *
      ∫⁻ p, f (subperiodAdjacentPaths b l r e.1 (Z n) (d, p)) ∂(ν.prod ν)
  have hG (n : Direction b → ℤ) : Measurable (G n) :=
    ((measurable_displacementPDF b l).mul ((measurable_displacementPDF b r).comp
      (measurable_const.sub measurable_id))).mul
      ((hf.comp (measurable_subperiodAdjacentPaths b l r e.1 (Z n))).lintegral_prod_right')
  obtain ⟨hK, hKTop⟩ := freeEndpointKernel_pos_ne_top b (add_pos hl hr) e
  rw [lintegral_freePinnedPathLaw b t e (w := fun ω ↦ f (subperiodCutPaths b u ω))
      (hf.comp (measurable_subperiodCutPaths b u)),
    ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hK.ne' hKTop, one_mul]
  let W := liftWindingEndpoint b e.1
  let H (n m : Direction b → ℤ) (Y : Configuration b) := G n (W (Y, m))
  have hW := liftWindingEndpoint_preserving b e.1
  have hH (n m : Direction b → ℤ) : Measurable (H n m) :=
    (hG n).comp (hW.measurable.comp (measurable_id.prodMk measurable_const))
  calc
    _ = ∑' n, ∫⁻ d, G n d := by
      unfold bridgeEndpointKernel bridgeWeightAverage
      apply tsum_congr
      intro n
      exact lintegral_loopBranchPath_subperiodCutPaths b hl hr e n hf
    _ = ∑' n, ∫⁻ Y : Configuration b, ∑' m, H n m Y := by
      apply tsum_congr
      intro n
      rw [← hW.lintegral_comp (hG n), lintegral_prod (fun p ↦ G n (W p))
        ((hG n).comp hW.measurable).aemeasurable]
      exact lintegral_congr (fun Y ↦ lintegral_count _)
    _ = ∫⁻ Y : Configuration b, ∑' m, ∑' n, H n m Y := by
      calc
        _ = ∫⁻ Y : Configuration b, ∑' n, ∑' m, H n m Y :=
          (lintegral_tsum (fun n ↦ (Measurable.tsum (hH n)).aemeasurable)).symm
        _ = _ := lintegral_congr (fun _ ↦ ENNReal.tsum_comm)
    _ = _ := by
      apply lintegral_congr
      intro Y
      have hMid (m : Direction b → ℤ) : displaceConfiguration b e.1 (W (Y, m)) = Y :=
        displaceConfiguration_windingDisplacement b (e.1, Y) m
      rw [lintegral_pinnedPair_eq_sum b hl hr (e.1, Y) (Y, e.2) (f := fun p ↦ f (Y, p))
        (hf.comp (measurable_const.prodMk measurable_id))]
      apply tsum_congr
      intro m
      obtain ⟨E, hE⟩ := exists_subperiodWindingEquiv b e.1 Y e.2 (W (Y, m)) (hMid m)
      let A (n : Direction b → ℤ) :=
        (displacementPDF b l (W (Y, m)) * displacementPDF b r (windingDisplacement b (Y, e.2) n)) *
          ∫⁻ β, f (Y, (loopBranchPath b l (e.1, Y) (m, β.1),
            loopBranchPath b r (Y, e.2) (n, β.2))) ∂(ν.prod ν)
      change (∑' n, H n m Y) = ∑' n, A n
      rw [← E.tsum_eq A]
      apply tsum_congr
      intro n
      have hRight : Z n - W (Y, m) = windingDisplacement b (Y, e.2) (E n) := hE n
      simp only [H, G, A, subperiodAdjacentPaths, loopBranchPath]
      rw [hRight, hMid m]
      rfl

/-- The midpoint marginal is the product of the adjacent free heat
densities relative to volume, normalized by the full heat density. -/
theorem freePinnedPathLaw_subperiodMidpoint (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e : LabelledEndpoints b) {f : Configuration b → ℝ≥0∞} (hf : Measurable f) :
    let K (t : ℝ) := bridgeEndpointKernel b t (fun _ ↦ 1)
    let u := subperiodCutTime l r hl hr
    K (l + r) e * (∫⁻ ω, f (ω u) ∂freePinnedPathLaw b (l + r) e) =
      ∫⁻ Y, (K l (e.1, Y) * K r (Y, e.2)) * f Y := by
  intro K u
  calc
    _ = ∫⁻ Y, (K l (e.1, Y) * K r (Y, e.2)) *
        ∫⁻ _p, f Y ∂(freePinnedPathLaw b l (e.1, Y)).prod (freePinnedPathLaw b r (Y, e.2)) :=
      freePinnedPathLaw_subperiodCut b hl hr e (hf.comp measurable_fst)
    _ = _ := by
      apply lintegral_congr
      intro Y
      have := isProbabilityMeasure_freePinnedPathLaw b hl (e.1, Y)
      have := isProbabilityMeasure_freePinnedPathLaw b hr (Y, e.2)
      simp only [lintegral_const, measure_univ, mul_one]

end
end BoseEinstein
