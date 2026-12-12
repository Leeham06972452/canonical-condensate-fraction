import BoseEinstein.OpenArmEndpointProduct
import BoseEinstein.OpenArmFreezeRecordedSection
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Exposing a subset of independently pinned arms -/

namespace BoseEinstein.OpenArmFreezeContext

open Classical MeasureTheory ProbabilityTheory

noncomputable section

variable {I A X Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A] [MeasurableSpace Ω]

/-- Separate the frozen and remaining trajectory coordinates at a proposed
terminal set. The endpoint data are kept separately. -/
def splitArmArray (F : Finset I) : ((I × Fin 2) → A) ≃ᵐ ((FrozenArm F → A) × (RemainingArm F → A)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I × Fin 2 ↦ A) (fun j ↦ j.1 ∈ F)

omit [Fintype I] in
theorem splitArmRecord_splitArmArray (F : Finset I) (ends : I → Fin 2 → X)
    (a : (I × Fin 2) → A) :
    splitArmRecord F ends ((splitArmArray F a).1) ((splitArmArray F a).2) =
      fun i s ↦ (a (i, s), ends i s) := by
  funext i s
  by_cases hi : i ∈ F <;> simp [splitArmRecord, splitArmArray, hi]

/-- Expose the prescribed frozen coordinates while retaining the original
conditioning variable, which can include the endpoints and exterior paths. -/
def exposeFrozenArmArray (F : Finset I) :
    (Ω × ((I × Fin 2) → A)) ≃ᵐ ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) :=
  ((MeasurableEquiv.refl Ω).prodCongr (splitArmArray F)).trans MeasurableEquiv.prodAssoc.symm

/-- The independent arm product separates into the two subproducts. -/
theorem openArmProductKernel_map_splitArmArray (F : Finset I) (κ : (I × Fin 2) → Kernel Ω A)
    [∀ j, IsMarkovKernel (κ j)] :
    (openArmProductKernel κ).map (splitArmArray F) =
      (openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)) ×ₖ
        (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)) := by
  ext ω : 1
  rw [Kernel.map_apply _ (splitArmArray F).measurable, Kernel.prod_apply]
  exact (measurePreserving_piEquivPiSubtypeProd (fun j ↦ κ j ω) (fun j ↦ j.1 ∈ F)).map_eq

private theorem prod_eq_compProd_comap_fst {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : Kernel Ω Y) [IsSFiniteKernel κ] (η : Kernel Ω Z) [IsSFiniteKernel η] :
    κ ×ₖ η = κ ⊗ₖ η.comap Prod.fst measurable_fst := by
  ext ω T hT
  rw [Kernel.prod_apply' _ _ _ hT, Kernel.compProd_apply hT]
  simp only [Kernel.comap_apply]

/-- Before either freezing test is applied, the measure on the exterior
data and the independent arm paths may expose the frozen paths first. -/
theorem map_compProd_exposeFrozenArmArray (F : Finset I) (ν : Measure Ω) [SFinite ν]
    (κ : (I × Fin 2) → Kernel Ω A) [∀ j, IsMarkovKernel (κ j)] :
    (ν ⊗ₘ openArmProductKernel κ).map (exposeFrozenArmArray F) =
      (ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)) ⊗ₘ
        (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst := by
  have hMap : ⇑(exposeFrozenArmArray (Ω := Ω) (A := A) F) =
      MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (splitArmArray F) := rfl
  rw [hMap, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (measurable_id.prodMap (splitArmArray F).measurable),
    ← Measure.compProd_map (splitArmArray F).measurable, openArmProductKernel_map_splitArmArray,
    prod_eq_compProd_comap_fst, Measure.compProd_assoc]

end
end BoseEinstein.OpenArmFreezeContext
