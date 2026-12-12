import BoseEinstein.LoopSplit
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Exposing the parameter of two independently pinned branches -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Expose the two records of independent branches together, before drawing
their paths from the corresponding conditional kernels. -/
theorem map_prod_compProd_interleaveProducts {X Y A B : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (κ : Kernel X A) (η : Kernel Y B) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    ((μ ⊗ₘ κ).prod (ν ⊗ₘ η)).map interleaveProducts = (μ.prod ν) ⊗ₘ (κ ∥ₖ η) := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  let F (q : (X × A) × (Y × B)) := f (interleaveProducts q)
  have hF : Measurable F := hf.comp interleaveProducts.measurable
  rw [lintegral_map hf interleaveProducts.measurable]
  change (∫⁻ p, F p ∂(μ ⊗ₘ κ).prod (ν ⊗ₘ η)) = _
  rw [lintegral_prod F hF.aemeasurable, Measure.lintegral_compProd hF.lintegral_prod_right',
    Measure.lintegral_compProd hf]
  let G (x : X) (y : Y) := ∫⁻ ab, f ((x, y), ab) ∂(κ ∥ₖ η) (x, y)
  have hG : Measurable (Function.uncurry G) := hf.lintegral_kernel_prod_right'
  change (∫⁻ x, ∫⁻ a, ∫⁻ yb, f ((x, yb.1), (a, yb.2)) ∂(ν ⊗ₘ η) ∂κ x ∂μ) =
    ∫⁻ xy, Function.uncurry G xy ∂μ.prod ν
  rw [lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro x
  let H (a : A) (y : Y) := ∫⁻ z, f ((x, y), (a, z)) ∂η y
  have hH : Measurable (Function.uncurry H) := by
    let η' : Kernel (A × Y) B := η.comap Prod.snd measurable_snd
    have : IsSFiniteKernel η' := inferInstanceAs (IsSFiniteKernel (η.comap (Prod.snd : A × Y → Y) measurable_snd))
    have harg : Measurable (fun q : (A × Y) × B ↦ ((x, q.1.2), (q.1.1, q.2))) :=
      (measurable_const.prodMk measurable_fst.snd).prodMk (measurable_fst.fst.prodMk measurable_snd)
    exact (hf.comp harg).lintegral_kernel_prod_right' (κ := η')
  calc
    _ = ∫⁻ a, ∫⁻ y, H a y ∂ν ∂κ x := by
      apply lintegral_congr
      intro a
      exact Measure.lintegral_compProd (hf.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)))
    _ = ∫⁻ y, ∫⁻ a, H a y ∂κ x ∂ν := lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      change (∫⁻ a, ∫⁻ z, f ((x, y), (a, z)) ∂η y ∂κ x) =
        ∫⁻ ab, f ((x, y), ab) ∂(κ ∥ₖ η) (x, y)
      rw [Kernel.parallelComp_apply]
      exact (lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable).symm

end
end BoseEinstein
