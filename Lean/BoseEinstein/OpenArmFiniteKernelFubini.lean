import BoseEinstein.ProductDensities
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Independent joint integrations for finite kernels -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators MeasureTheory

noncomputable section

variable {J Y X : Type*} [Fintype J] [MeasurableSpace Y] [MeasurableSpace X]

/-- The finite product of path kernels at a common parameter. -/
def openArmFiniteProductKernel (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)] :
    Kernel Y (J → X) where
  toFun y := Measure.pi fun j ↦ κ j y
  measurable' := by
    have (y : Y) : IsFiniteMeasure (Measure.pi fun j ↦ κ j y) := inferInstance
    refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      simp only [Measure.pi_pi]
      exact Finset.measurable_prod _ (fun j _ ↦ (κ j).measurable_coe (hs j (Set.mem_univ j)))
    · simp only [Measure.pi_univ]
      exact Finset.measurable_prod _ (fun j _ ↦ (κ j).measurable_coe MeasurableSet.univ)

theorem openArmFiniteProductKernel_apply (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)] (y : Y) :
    openArmFiniteProductKernel κ y = Measure.pi (fun j ↦ κ j y) := rfl

instance (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)] :
    IsFiniteKernel (openArmFiniteProductKernel κ) := by
  refine ⟨∏ j, (κ j).bound, ENNReal.prod_lt_top (fun j _ ↦ (κ j).bound_lt_top), fun y ↦ ?_⟩
  rw [openArmFiniteProductKernel_apply, Measure.pi_univ]
  exact Finset.prod_le_prod (fun j _ ↦ (κ j).measure_le_bound y Set.univ)

/-- The path kernel at independently sampled coordinate parameters. -/
def openArmIndependentKernels (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)] :
    Kernel (J → Y) (J → X) :=
  openArmFiniteProductKernel (fun j ↦ (κ j).comap (fun y ↦ y j) (measurable_pi_apply j))

instance (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)] :
    IsFiniteKernel (openArmIndependentKernels κ) := by
  unfold openArmIndependentKernels
  infer_instance

theorem openArmIndependentKernels_apply (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)]
    (y : J → Y) : openArmIndependentKernels κ y = Measure.pi (fun j ↦ κ j (y j)) := rfl

/-- Sample the independent parameters and then their conditional path
array, or take the product of the individual joint laws. -/
theorem map_compProd_openArmIndependentKernels (μ : J → Measure Y) [∀ j, IsFiniteMeasure (μ j)]
    (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)] :
    ((Measure.pi μ) ⊗ₘ openArmIndependentKernels κ).map
      (fun p : (J → Y) × (J → X) ↦ fun j ↦ (p.1 j, p.2 j)) =
      Measure.pi (fun j ↦ μ j ⊗ₘ κ j) := by
  let T (p : (J → Y) × (J → X)) (j : J) := (p.1 j, p.2 j)
  have hT : Measurable T := measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  change (((Measure.pi μ) ⊗ₘ openArmIndependentKernels κ).map T) = _
  symm
  apply Measure.pi_eq
  intro s hs
  have hs₀ : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hPre (y : J → Y) : Prod.mk y ⁻¹' (T ⁻¹' Set.univ.pi s) =
      Set.univ.pi (fun j ↦ Prod.mk (y j) ⁻¹' s j) := by
    ext x
    simp [T]
  rw [Measure.map_apply hT hs₀, Measure.compProd_apply (hT hs₀)]
  calc
    _ = ∫⁻ y, ∏ j, κ j (y j) (Prod.mk (y j) ⁻¹' s j) ∂Measure.pi μ := by
      apply lintegral_congr
      intro y
      rw [hPre, openArmIndependentKernels_apply, Measure.pi_pi]
    _ = ∏ j, ∫⁻ y, κ j y (Prod.mk y ⁻¹' s j) ∂μ j :=
      lintegral_fintype_prod_ennreal μ _ (fun j ↦ Kernel.measurable_kernel_prodMk_left (κ := κ j) (hs j))
    _ = _ := Finset.prod_congr rfl fun j _ ↦ (Measure.compProd_apply (hs j)).symm

/-- The product joint law in iterated integral form. -/
theorem lintegral_openArmIndependentKernels (μ : J → Measure Y) [∀ j, IsFiniteMeasure (μ j)]
    (κ : J → Kernel Y X) [∀ j, IsFiniteKernel (κ j)] {f : (J → Y × X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ∫⁻ x, f (fun j ↦ (y j, x j)) ∂Measure.pi (fun j ↦ κ j (y j)) ∂Measure.pi μ) =
      ∫⁻ p, f p ∂Measure.pi (fun j ↦ μ j ⊗ₘ κ j) := by
  let T (p : (J → Y) × (J → X)) (j : J) := (p.1 j, p.2 j)
  have hT : Measurable T := measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  change (∫⁻ y, ∫⁻ x, (f ∘ T) (y, x) ∂openArmIndependentKernels κ y ∂Measure.pi μ) = _
  rw [← Measure.lintegral_compProd (hf.comp hT)]
  exact (lintegral_map hf hT).symm.trans
    (congrArg (fun ν ↦ ∫⁻ p, f p ∂ν) (map_compProd_openArmIndependentKernels μ κ))

end
end BoseEinstein
