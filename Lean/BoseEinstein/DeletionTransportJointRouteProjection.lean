import BoseEinstein.DeletionTransportOrderedRouteSection
import BoseEinstein.DeletionTransportRouteProjection

/-! # Deletion with the common route exterior retained -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

open private map_normalizedDensity_split_fst from BoseEinstein.DeletionTransportRouteProjection

noncomputable section

variable {Z U Y X : Type*}
  [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Y] [MeasurableSpace X]

/-- Integrate the deleted coordinate at each fixed exterior and surviving
array. -/
def deletionRouteMarginalWeight (μ : Measure X) (e : U ≃ᵐ (Y × X))
    (W : Z × U → ℝ) (p : Z × Y) : ℝ :=
  ∫ x, W (p.1, e.symm (p.2, x)) ∂μ

/-- The normalized conditional density of the surviving route positions. -/
def deletionRouteMarginalDensity (ν : Measure Y) (μ : Measure X) (e : U ≃ᵐ (Y × X))
    (W : Z × U → ℝ) (p : Z × Y) : ℝ :=
  deletionNormalizedDensity ν (fun y ↦ deletionRouteMarginalWeight μ e W (p.1, y)) p.2

theorem measurable_deletionRouteMarginalDensity (ν : Measure Y) [SFinite ν]
    (μ : Measure X) [SFinite μ] (e : U ≃ᵐ (Y × X)) {W : Z × U → ℝ} (hW : Measurable W) :
    Measurable (deletionRouteMarginalDensity ν μ e W) := by
  have hMeas : Measurable (fun p : (Z × Y) × X ↦ W (p.1.1, e.symm (p.1.2, p.2))) :=
    hW.comp ((measurable_fst.comp measurable_fst).prodMk
      (e.symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hMarg : Measurable (deletionRouteMarginalWeight μ e W) :=
    hMeas.stronglyMeasurable.integral_prod_right'.measurable
  exact hMarg.div (hMarg.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)

/-- If the conditional section partitions are positive, projection past
the endpoint preserves the exterior marginal and yields an integrable joint
density on the exterior and the surviving coordinates. -/
theorem deletionRouteMarginalDensity_joint (ξ : Measure Z) [IsFiniteMeasure ξ]
    (ρ : Measure U) [IsFiniteMeasure ρ] (ν : Measure Y) [IsFiniteMeasure ν]
    (μ : Measure X) [IsFiniteMeasure μ] (e : U ≃ᵐ (Y × X))
    (he : MeasurePreserving e ρ (ν.prod μ)) {W : Z × U → ℝ}
    (hW : Measurable W) (hW₀ : ∀ p, 0 ≤ W p)
    (hPos : ∀ᵐ z ∂ξ, 0 < ∫ u, W (z, u) ∂ρ) :
    let q := deletionRouteMarginalDensity ν μ e W
    Integrable q (ξ.prod ν) ∧ (∀ p, 0 ≤ q p) ∧
      (ξ ⊗ₘ deletionExteriorConditional ρ W).map (Prod.map id (Prod.fst ∘ e)) =
        (ξ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (q p)) := by
  intro q
  have hq : Measurable q := measurable_deletionRouteMarginalDensity ν μ e hW
  have hMarg₀ (p : Z × Y) : 0 ≤ deletionRouteMarginalWeight μ e W p :=
    integral_nonneg fun x ↦ hW₀ (p.1, e.symm (p.2, x))
  have hq₀ (p : Z × Y) : 0 ≤ q p := div_nonneg (hMarg₀ p) (integral_nonneg fun y ↦ hMarg₀ (p.1, y))
  have hSections : ∀ᵐ z ∂ξ, Integrable (fun y ↦ q (z, y)) ν ∧ (∫ y, q (z, y) ∂ν) = 1 := by
    filter_upwards [hPos] with z hz
    have hWint : Integrable (fun u ↦ W (z, u)) ρ := by
      by_contra hn
      exact hz.ne' (integral_undef hn)
    have hSplitI : Integrable (fun p : Y × X ↦ W (z, e.symm p)) (ν.prod μ) :=
      (he.symm e).integrable_comp_of_integrable hWint
    have hMargI : Integrable (fun y ↦ deletionRouteMarginalWeight μ e W (z, y)) ν :=
      hSplitI.integral_prod_left
    have hMass : (∫ y, deletionRouteMarginalWeight μ e W (z, y) ∂ν) = ∫ u, W (z, u) ∂ρ := by
      change (∫ y, ∫ x, W (z, e.symm (y, x)) ∂μ ∂ν) = _
      rw [← integral_prod _ hSplitI]
      exact (he.symm e).integral_comp' (fun u ↦ W (z, u))
    change Integrable (deletionNormalizedDensity ν (fun y ↦ deletionRouteMarginalWeight μ e W (z, y))) ν ∧
      (∫ y, deletionNormalizedDensity ν (fun y ↦ deletionRouteMarginalWeight μ e W (z, y)) y ∂ν) = 1
    exact ⟨hMargI.div_const _, deletionNormalizedDensity_integral (hMass ▸ hz.ne')⟩
  have hJoint : Integrable q (ξ.prod ν) := by
    refine (integrable_prod_iff hq.aestronglyMeasurable).mpr ⟨hSections.mono fun _ h ↦ h.1, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hq₀ _)]
    exact (integrable_const (1 : ℝ)).congr (hSections.mono fun _ h ↦ h.2.symm)
  refine ⟨hJoint, hq₀, ?_⟩
  let κ := (Kernel.const Z ν).withDensity (fun z y ↦ ENNReal.ofReal (q (z, y)))
  have hDen : Measurable (Function.uncurry fun z y ↦ ENNReal.ofReal (q (z, y))) :=
    hq.ennreal_ofReal
  have hκ : IsSFiniteKernel κ := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hK : ξ ⊗ₘ κ = (ξ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (q p)) := by
    rw [show κ = (Kernel.const Z ν).withDensity (fun z y ↦ ENNReal.ofReal (q (z, y))) from rfl,
      Measure.compProd_withDensity hDen, Measure.compProd_const]
  rw [← hK, ← Measure.compProd_map (measurable_fst.comp e.measurable)]
  apply Measure.compProd_congr
  filter_upwards [hPos] with z hz
  rw [Kernel.map_apply _ (measurable_fst.comp e.measurable),
    deletionExteriorConditional_apply ρ hW]
  have hSec : Measurable (fun u ↦ W (z, u)) := hW.comp (measurable_const.prodMk measurable_id)
  have hWint : Integrable (fun u ↦ W (z, u)) ρ := by
    by_contra hn
    exact hz.ne' (integral_undef hn)
  have hKSec : κ z = ν.withDensity (fun y ↦ ENNReal.ofReal (q (z, y))) := by
    simp only [κ, Kernel.withDensity_apply _ hDen, Kernel.const_apply]
  rw [hKSec]
  exact map_normalizedDensity_split_fst e he hSec (fun u ↦ hW₀ (z, u)) hWint

/-- A uniform conditional comparison on the ordered surviving coordinates
also bounds the joint projected laws with their common exterior marginal. -/
theorem deletionJointRouteProjection_totalVariation_le
    (ξ : Measure Z) [IsProbabilityMeasure ξ] (ρ : Measure U) [IsFiniteMeasure ρ]
    (ν : Measure Y) [IsFiniteMeasure ν] (μ : Measure X) [IsFiniteMeasure μ]
    (e₁ e₂ : U ≃ᵐ (Y × X))
    (he₁ : MeasurePreserving e₁ ρ (ν.prod μ)) (he₂ : MeasurePreserving e₂ ρ (ν.prod μ))
    (W₁ W₂ : Z × U → ℝ) (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hW₁₀ : ∀ p, 0 ≤ W₁ p) (hW₂₀ : ∀ p, 0 ≤ W₂ p)
    (hPos₁ : ∀ᵐ z ∂ξ, 0 < ∫ u, W₁ (z, u) ∂ρ)
    (hPos₂ : ∀ᵐ z ∂ξ, 0 < ∫ u, W₂ (z, u) ∂ρ)
    {T : Type*} [MeasurableSpace T] {φ : Z × Y → T} (hφ : Measurable φ) (δ : ℝ) :
    let q₁ := deletionRouteMarginalDensity ν μ e₁ W₁
    let q₂ := deletionRouteMarginalDensity ν μ e₂ W₂
    let P := fun (e : U ≃ᵐ (Y × X)) W ↦
      (ξ ⊗ₘ deletionExteriorConditional ρ W).map (φ ∘ Prod.map id (Prod.fst ∘ e))
    (∀ᵐ z ∂ξ, (∫ y, |q₁ (z, y) - q₂ (z, y)| ∂ν) ≤ δ) →
    ∃ (hFin₁ : IsFiniteMeasure (P e₁ W₁)) (hFin₂ : IsFiniteMeasure (P e₂ W₂)),
      SignedMeasure.totalVariation
        (@Measure.toSignedMeasure _ _ (P e₁ W₁) hFin₁ -
          @Measure.toSignedMeasure _ _ (P e₂ W₂) hFin₂) Set.univ ≤ ENNReal.ofReal δ := by
  intro q₁ q₂ P hClose
  obtain ⟨hi₁, hn₁, hLaw₁⟩ := deletionRouteMarginalDensity_joint ξ ρ ν μ e₁ he₁ hW₁ hW₁₀ hPos₁
  obtain ⟨hi₂, hn₂, hLaw₂⟩ := deletionRouteMarginalDensity_joint ξ ρ ν μ e₂ he₂ hW₂ hW₂₀ hPos₂
  have hP (e : U ≃ᵐ (Y × X)) (W : Z × U → ℝ) (q : Z × Y → ℝ)
      (hLaw : (ξ ⊗ₘ deletionExteriorConditional ρ W).map (Prod.map id (Prod.fst ∘ e)) =
        (ξ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (q p))) :
      P e W = ((ξ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (q p))).map φ := by
    have heMap : Measurable (Prod.map id (Prod.fst ∘ e) : Z × U → Z × Y) :=
      measurable_id.prodMap (measurable_fst.comp e.measurable)
    change (ξ ⊗ₘ deletionExteriorConditional ρ W).map (φ ∘ Prod.map id (Prod.fst ∘ e)) = _
    rw [← Measure.map_map hφ heMap, hLaw]
  have hMeasure₁ := hP e₁ W₁ q₁ hLaw₁
  have hMeasure₂ := hP e₂ W₂ q₂ hLaw₂
  let f₁ := (ξ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (q₁ p))
  let f₂ := (ξ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (q₂ p))
  have : IsFiniteMeasure f₁ := isFiniteMeasure_withDensity_ofReal hi₁.2
  have : IsFiniteMeasure f₂ := isFiniteMeasure_withDensity_ofReal hi₂.2
  have hFin₁ : IsFiniteMeasure (P e₁ W₁) := by rw [hMeasure₁]; exact inferInstanceAs (IsFiniteMeasure (f₁.map φ))
  have hFin₂ : IsFiniteMeasure (P e₂ W₂) := by rw [hMeasure₂]; exact inferInstanceAs (IsFiniteMeasure (f₂.map φ))
  refine ⟨hFin₁, hFin₂, ?_⟩
  have hMap₁ : (P e₁ W₁).toSignedMeasure = ((ξ.prod ν).withDensityᵥ q₁).map φ := by
    rw [← deletion_withDensity_toSignedMeasure hi₁ (Eventually.of_forall hn₁), ← deletion_toSignedMeasure_map hφ]
    ext s hs
    rw [Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
      measureReal_def, measureReal_def, hMeasure₁]
  have hMap₂ : (P e₂ W₂).toSignedMeasure = ((ξ.prod ν).withDensityᵥ q₂).map φ := by
    rw [← deletion_withDensity_toSignedMeasure hi₂ (Eventually.of_forall hn₂), ← deletion_toSignedMeasure_map hφ]
    ext s hs
    rw [Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
      measureReal_def, measureReal_def, hMeasure₂]
  rw [hMap₁, hMap₂]
  apply (deletionProjected_totalVariation_le hφ hi₁ hi₂).trans
  apply ENNReal.ofReal_le_ofReal
  have hI : Integrable (fun p ↦ |q₁ p - q₂ p|) (ξ.prod ν) := (hi₁.sub hi₂).abs
  rw [integral_prod _ hI]
  calc
    _ ≤ ∫ _ : Z, δ ∂ξ := integral_mono_ae hI.integral_prod_left (integrable_const _) hClose
    _ = _ := by simp

end
end BoseEinstein
