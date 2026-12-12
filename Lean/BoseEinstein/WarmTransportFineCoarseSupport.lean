import BoseEinstein.WarmTransportCrossedFineGibbsProjection

/-! Coarse held tests survive the exact weighted projection to a fine route. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal

noncomputable section
set_option quotPrecheck false

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (retained : Fin (n + 1) ↪ s.Active) (hRetained : t.root ∉ deletionOrderedRouteSupport retained)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)

local notation "X" => Torus b.side
local notation "C" => s.PhysicalFreezeBranchRecord t.frozen
local notation "E" => s.WarmTransportOrderedHeld t retained hRetained
local notation "EA" => s.warmTransportOrderedClosedRoute t retained hRetained
local notation "ER" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "H" => s.WarmTransportOrderedHeld t route hRoute
local notation "coarsen" => s.warmTransportHeldOfSubroute t retained hRetained route hRoute
local notation "read" => Prod.fst ∘ ER ∘ (EA).symm

/-- The coarse held marginal is unchanged after projecting a fine route
and forgetting the newly exposed fixed positions. -/
theorem map_warmTransportFineHeldProjection_coarsen
    (hSub : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport retained)
    (μ : Measure E) [SFinite μ] (κ : Kernel E (Fin (n + 1) → X)) [IsMarkovKernel κ] :
    ((s.warmTransportFineHeldProjection t retained hRetained route hRoute κ ∘ₘ μ).map coarsen) = μ := by
  have hRead : Measurable (read : E × (Fin (n + 1) → X) → H) :=
    ((ER).measurable.comp (EA).symm.measurable).fst
  have hCoarsen : Measurable coarsen := s.measurable_warmTransportHeldOfSubroute t retained hRetained route hRoute
  have hFactor := s.warmTransportHeldOfSubroute_eq_comp t retained hRetained route hRoute hSub
  change ((deletionFineHeldKernel κ (read : E × (Fin (n + 1) → X) → H) ∘ₘ μ).map coarsen) = μ
  rw [deletionFineHeldKernel_comp μ κ _ hRead, Measure.map_map hCoarsen hRead]
  have hFun : coarsen ∘ (read : E × (Fin (n + 1) → X) → H) = Prod.fst := by
    funext z
    have h := congrFun hFactor ((EA).symm z)
    change (EA ((EA).symm z)).1 = coarsen ((ER ((EA).symm z)).1) at h
    rw [(EA).apply_symm_apply] at h
    exact h.symm
  rw [hFun]
  exact Measure.fst_compProd μ κ

/-- Any almost-everywhere coarse held property remains valid under the
original accepted atom projected to the fine held coordinates. -/
theorem ae_warmTransportFineHeldProjection_of_coarse
    (hSub : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport retained)
    (μ : Measure E) [SFinite μ] (κ : Kernel E (Fin (n + 1) → X)) [IsMarkovKernel κ]
    (g : E → ℝ≥0∞) {good : E → Prop} (hg : ∀ᵐ a ∂μ, good a) :
    ∀ᵐ a ∂(s.warmTransportFineHeldProjection t retained hRetained route hRoute κ ∘ₘ μ.withDensity g),
      good (coarsen a) := by
  have hh := (withDensity_absolutelyContinuous μ g).ae_le hg
  have hMap := s.map_warmTransportFineHeldProjection_coarsen t retained hRetained route hRoute hSub
    (μ.withDensity g) κ
  have hCoarsen : Measurable coarsen := s.measurable_warmTransportHeldOfSubroute t retained hRetained route hRoute
  have hPres : MeasurePreserving coarsen
      (s.warmTransportFineHeldProjection t retained hRetained route hRoute κ ∘ₘ μ.withDensity g)
      (μ.withDensity g) := ⟨hCoarsen, hMap⟩
  exact hPres.quasiMeasurePreserving.ae hh

end
end BoseEinstein.OpenArmWholePeriodStitch

