import BoseEinstein.WarmTransportPhysicalSubrouteLaw

/-! The accepted route atom may be evaluated before or after passing to
the physical coordinates that fix every retained mark off that route. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {C E U H : Type*}
  [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace H]

/-- Sample the actual moving coordinates and extract the finer held record. -/
def deletionFineHeldKernel (κ : Kernel E U) (read : E × U → H) : Kernel E H :=
  (Kernel.id ×ₖ κ).map read

theorem deletionFineHeldKernel_apply (κ : Kernel E U) [IsSFiniteKernel κ] (read : E × U → H)
    (hRead : Measurable read) (e : E) :
    deletionFineHeldKernel κ read e = (κ e).map (fun u ↦ read (e, u)) := by
  rw [deletionFineHeldKernel, Kernel.map_apply _ hRead, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map hRead measurable_prodMk_left]
  rfl

theorem deletionFineHeldKernel_comp (μ : Measure E) [SFinite μ] (κ : Kernel E U)
    [IsSFiniteKernel κ] (read : E × U → H) (hRead : Measurable read) :
    deletionFineHeldKernel κ read ∘ₘ μ = (μ ⊗ₘ κ).map read := by
  ext A hA
  rw [Measure.bind_apply hA (deletionFineHeldKernel κ read).aemeasurable,
    Measure.map_apply hRead hA, Measure.compProd_apply (hRead hA)]
  apply lintegral_congr
  intro e
  have hSection : Measurable (fun u ↦ read (e, u)) := hRead.comp measurable_prodMk_left
  rw [deletionFineHeldKernel_apply κ read hRead, Measure.map_apply hSection hA]
  rfl

/-- Weighting the coarse held record by an accepted atom and passing to the
fine held record gives the weighted projection of the same physical law. -/
theorem deletionFineHeldKernel_comp_withDensity (P : Measure C) (split : C ≃ᵐ E × U)
    (μ : Measure E) [SFinite μ] (κ : Kernel E U) [IsSFiniteKernel κ]
    (hCoarse : P.map split = μ ⊗ₘ κ) (fine : C → H) (hFine : Measurable fine)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    deletionFineHeldKernel κ (fine ∘ split.symm) ∘ₘ μ.withDensity g =
      (P.withDensity (g ∘ Prod.fst ∘ split)).map fine := by
  let _ : SFinite (μ.withDensity g) := inferInstance
  have hSplit : MeasurePreserving split P (μ ⊗ₘ κ) := ⟨split.measurable, hCoarse⟩
  have hDensity : (μ ⊗ₘ κ).withDensity (g ∘ Prod.fst) = (μ.withDensity g) ⊗ₘ κ :=
    (Measure.withDensity_compProd hg).symm
  rw [deletionFineHeldKernel_comp _ _ _ (hFine.comp split.symm.measurable),
    ← hDensity, ← map_withDensity_comp_of_preserving hSplit (hg.comp measurable_fst),
    Measure.map_map (hFine.comp split.symm.measurable) split.measurable]
  congr 1
  ext p
  simp

/-- Read the accepted atom on the fine exterior with its original weight.
All restrictions that only see the coarse held record are transported too. -/
theorem deletionFineHeldKernel_comp_restrict_withDensity (P : Measure C) (split : C ≃ᵐ E × U)
    (μ : Measure E) [SFinite μ] (κ : Kernel E U) [IsSFiniteKernel κ]
    (B : Set E) (hB : MeasurableSet B)
    (hCoarse : (P.restrict ((Prod.fst ∘ split) ⁻¹' B)).map split = μ ⊗ₘ κ)
    (fine : C → H) (coarsen : H → E) (hFine : Measurable fine) (hCoarsen : Measurable coarsen)
    (hFactor : (Prod.fst ∘ split : C → E) = coarsen ∘ fine) (ν : Measure H)
    (hFineLaw : P.map fine = ν) (g : E → ℝ≥0∞) (hg : Measurable g) :
    deletionFineHeldKernel κ (fine ∘ split.symm) ∘ₘ μ.withDensity g =
      (ν.restrict (coarsen ⁻¹' B)).withDensity (g ∘ coarsen) := by
  rw [deletionFineHeldKernel_comp_withDensity _ split μ κ hCoarse fine hFine g hg, hFactor]
  have hRestrict : MeasurePreserving fine (P.restrict (fine ⁻¹' (coarsen ⁻¹' B)))
      (ν.restrict (coarsen ⁻¹' B)) :=
    ⟨hFine, (Measure.restrict_map hFine (hCoarsen hB)).symm.trans
      (congrArg (fun m : Measure H ↦ m.restrict (coarsen ⁻¹' B)) hFineLaw)⟩
  exact map_withDensity_comp_of_preserving hRestrict (hg.comp hCoarsen)

end
end BoseEinstein
