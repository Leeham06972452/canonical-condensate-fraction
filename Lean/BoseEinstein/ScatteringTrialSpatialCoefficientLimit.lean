import BoseEinstein.ScatteringTrialFiniteKernelCoefficients
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cutoff loop and open-chain coefficients converge to their spatial integrals
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology ComplexConjugate
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition

noncomputable section

private theorem continuous_scatteringFiniteSpatialKernel (L : SideLength) (β m : ℝ) (A : Finset Mode) :
    Continuous (fun p : Torus L × Torus L ↦ scatteringFiniteSpatialKernel L β m A p.1 p.2) := by
  have hPlane (k : Mode) : Continuous (planeWave L k) := continuous_const.mul
    (continuous_finsetProd _ (fun j _ ↦ (fourier (k j)).continuous.comp (continuous_apply j)))
  exact continuous_finsetSum _ (fun k _ ↦
    (continuous_const.mul (Complex.continuous_conj.comp ((hPlane k.val).comp continuous_snd))).mul
      ((hPlane k.val).comp continuous_fst))

theorem norm_scatteringFiniteSpatialKernel_le (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ)
    (A : Finset Mode) (x y : Torus L) :
    ‖scatteringFiniteSpatialKernel L β m A x y‖ ≤ (∑' k, massiveIdealModeWeight L β m k) * (L.val ^ 3)⁻¹ := by
  change ‖∑ k : A, scatteringThermalKernelMode L β m y x k.val‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_scatteringThermalKernelMode]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg L.property.le 3))
  exact (Finset.sum_attach A (massiveIdealModeWeight L β m)).trans_le
    ((summable_massiveIdealModeWeight L hβ m).sum_le_tsum A (fun _ _ ↦ Real.exp_nonneg _))

theorem tendsto_scatteringFiniteSpatialKernel (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ)
    (x y : Torus L) :
    Tendsto (fun A ↦ scatteringFiniteSpatialKernel L β m A x y) atTop
      (𝓝 ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ)) := by
  have h := (summable_scatteringThermalKernelMode L hβ m y x).hasSum
  rw [tsum_scatteringThermalKernelMode_eq L hβ m y x, scatteringSpatialThermalKernel,
    freeTorusHeatKernel_symm L _ y x] at h
  refine h.congr ?_
  intro A
  exact (Finset.sum_attach A (scatteringThermalKernelMode L β m y x)).symm


private theorem tendsto_integral_edgeProducts {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (ν : Measure Ω) [IsFiniteMeasure ν] (left right : J → I) {g : Ω → ℂ}
    (hg : Measurable g) (hg₁ : ∀ x, ‖g x‖ ≤ 1)
    (B : ℕ → Ω × Ω → ℂ) (Blimit : Ω × Ω → ℂ) (C : ℝ) (hB : ∀ n, Measurable (B n))
    (hBound : ∀ n p, ‖B n p‖ ≤ C) (hLim : ∀ p, Tendsto (fun n ↦ B n p) atTop (𝓝 (Blimit p))) :
    Tendsto (fun N : ℕ ↦ ∫ X : I → Ω, (∏ i, g (X i)) *
      ∏ j, B N (X (left j), X (right j)) ∂Measure.pi (fun _ ↦ ν)) atTop
      (𝓝 (∫ X : I → Ω, (∏ i, g (X i)) *
        ∏ j, Blimit (X (left j), X (right j)) ∂Measure.pi (fun _ ↦ ν))) := by
  let μ := Measure.pi (fun _ : I ↦ ν)
  let f (X : I → Ω) := ∏ i, g (X i)
  let G (N : ℕ) (X : I → Ω) := ∏ j, B N (X (left j), X (right j))
  let H (X : I → Ω) := ∏ j, Blimit (X (left j), X (right j))
  have hf : Measurable f := Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))
  have hG (N : ℕ) : Measurable (G N) := Finset.measurable_fun_prod _ (fun j _ ↦
    (hB N).comp ((measurable_pi_apply (left j)).prodMk (measurable_pi_apply (right j))))
  have hfg (N : ℕ) : AEStronglyMeasurable (fun X ↦ f X * G N X) μ := (hf.mul (hG N)).aestronglyMeasurable
  have hProduct (N : ℕ) (X : I → Ω) : ‖f X * G N X‖ ≤ C ^ Fintype.card J := by
    rw [norm_mul]
    have hF : ‖f X‖ ≤ 1 := by
      change ‖∏ i, g (X i)‖ ≤ 1
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hg₁ (X i))
    refine (mul_le_of_le_one_left (norm_nonneg _) hF).trans ?_
    change ‖∏ j, B N (X (left j), X (right j))‖ ≤ _
    rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hBound N (X (left j), X (right j)))
  have hPt (X : I → Ω) : Tendsto (fun N ↦ f X * G N X) atTop (𝓝 (f X * H X)) := by
    apply tendsto_const_nhds.mul
    apply tendsto_finsetProd
    intro j _
    exact hLim (X (left j), X (right j))
  exact tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ C ^ Fintype.card J)
    hfg (integrable_const _) (fun N ↦ Eventually.of_forall (hProduct N)) (Eventually.of_forall hPt)

/-- Every fixed finite product of cutoff thermal edges converges after
integration against bounded physical position multipliers. -/
theorem tendsto_integral_scatteringSpatialEdges (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ)
    {I J : Type*} [Fintype I] [Fintype J] (left right : J → I)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∫ X : I → Torus L, (∏ i, ((g (X i)).toReal : ℂ)) *
      ∏ j, scatteringFiniteSpatialKernel L β m (scatteringCoherentModeExhaustion N) (X (left j)) (X (right j))
      ∂Measure.pi (fun _ ↦ volume)) atTop
      (𝓝 (∫ X : I → Torus L, (∏ i, ((g (X i)).toReal : ℂ)) *
        ∏ j, ((scatteringSpatialThermalKernel L β m (X (left j)) (X (right j))).toReal : ℂ)
        ∂Measure.pi (fun _ ↦ volume))) := by
  let ν := (volume : Measure (Torus L))
  let : IsFiniteMeasure ν := ⟨by rw [torus_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  let q (x : Torus L) : ℂ := (g x).toReal
  let B (N : ℕ) (p : Torus L × Torus L) :=
    scatteringFiniteSpatialKernel L β m (scatteringCoherentModeExhaustion N) p.1 p.2
  let Blimit (p : Torus L × Torus L) : ℂ := (scatteringSpatialThermalKernel L β m p.1 p.2).toReal
  let C := (∑' k, massiveIdealModeWeight L β m k) * (L.val ^ 3)⁻¹
  have hq : Measurable q := Complex.continuous_ofReal.measurable.comp hg.ennreal_toReal
  have hq₁ (x : Torus L) : ‖q x‖ ≤ 1 := by
    change ‖((g x).toReal : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hg₁ x)).trans_eq ENNReal.toReal_one
  exact tendsto_integral_edgeProducts ν left right hq hq₁ B Blimit C
    (fun _ ↦ (continuous_scatteringFiniteSpatialKernel L β m _).measurable)
    (fun n p ↦ norm_scatteringFiniteSpatialKernel_le L hβ m _ p.1 p.2)
    (fun p ↦ (tendsto_scatteringFiniteSpatialKernel L hβ m p.1 p.2).comp tendsto_scatteringCoherentModeExhaustion)

end
end BoseEinstein

