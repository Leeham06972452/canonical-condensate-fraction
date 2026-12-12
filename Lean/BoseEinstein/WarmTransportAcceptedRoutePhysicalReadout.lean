import BoseEinstein.WarmTransportCommonAcceptedProbability
import BoseEinstein.WarmTransportFinePhysicalStratum
import BoseEinstein.WarmTransportCommonTiltReadoutMarkov

/-! Changing a full held Gibbs section and changing the selected subroute
reconstruct the same physical record. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

open private warmTransportOrderedClosedRoute_held_eq_of_fixed
  from BoseEinstein.WarmTransportPhysicalSubrouteLaw

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1600000

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "route" => ordered.trans all
local notation "S" => deletionOrderedRouteSupport ordered
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "ER" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "split" => deletionOrderedRouteSplit ordered X

/-- Updating the selected position array reconstructs the same closed
physical record in the full held chart or the subroute chart. -/
theorem warmTransportOrderedSubroute_reconstruct
    (a : Held) (out : {i : I // i ∉ S} → X) (u w : Fin (m + 1) → X) :
    (EA).symm (a, (split).symm (out, u)) =
      (ER).symm ((ER ((EA).symm (a, (split).symm (out, w)))).1, u) := by
  let U := (EA).symm (a, (split).symm (out, u))
  let W := (EA).symm (a, (split).symm (out, w))
  have hU : EA U = (a, (split).symm (out, u)) := (EA).apply_symm_apply _
  have hW : EA W = (a, (split).symm (out, w)) := (EA).apply_symm_apply _
  have hUExt : U.1.2 = a.1.1.2 := by
    exact congrArg (fun z : s.OpenRootFreezeRecord t.root t.frozen × X ↦ z.1.1.2)
      (s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t all hAll a ((split).symm (out, u)))
  have hWExt : W.1.2 = a.1.1.2 := by
    exact congrArg (fun z : s.OpenRootFreezeRecord t.root t.frozen × X ↦ z.1.1.2)
      (s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t all hAll a ((split).symm (out, w)))
  have hUFr : U.2 = a.1.2 := by
    exact congrArg (fun z : s.OpenRootFreezeRecord t.root t.frozen × X ↦ z.1.2)
      (s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t all hAll a ((split).symm (out, u)))
  have hWFr : W.2 = a.1.2 := by
    exact congrArg (fun z : s.OpenRootFreezeRecord t.root t.frozen × X ↦ z.1.2)
      (s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t all hAll a ((split).symm (out, w)))
  have hFixed : (ER U).1 = (ER W).1 := by
    apply warmTransportOrderedClosedRoute_held_eq_of_fixed s t route hRoute U W
      _ (hUExt.trans hWExt.symm) (hUFr.trans hWFr.symm)
    intro j hj
    by_cases h : ∃ i, j = s.rootExposedVertex (all i)
    · obtain ⟨i, rfl⟩ := h
      have hi : i ∉ S := by
        intro he
        obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp he
        exact hj l rfl
      rw [← s.warmTransportOrderedClosedRoute_position t all hAll U i, hU,
        ← s.warmTransportOrderedClosedRoute_position t all hAll W i, hW]
      exact (deletionOrderedRouteSplit_symm_exterior ordered out u ⟨i, hi⟩).trans
        (deletionOrderedRouteSplit_symm_exterior ordered out w ⟨i, hi⟩).symm
    · exact s.warmTransportOrderedClosedRoute_symm_off_route t all hAll a
        ((split).symm (out, u)) ((split).symm (out, w)) j (fun i hi ↦ h ⟨i, hi⟩)
  have hPos : (ER U).2 = u := by
    funext i
    rw [s.warmTransportOrderedClosedRoute_position t route hRoute U i]
    change U.1.1 (s.rootExposedVertex (all (ordered i))) = u i
    rw [← s.warmTransportOrderedClosedRoute_position t all hAll U (ordered i), hU]
    exact deletionOrderedRouteSplit_symm_mark ordered out u i
  calc
    U = (ER).symm (ER U) := ((ER).symm_apply_apply U).symm
    _ = (ER).symm ((ER W).1, u) := congrArg (ER).symm (Prod.ext hFixed hPos)

/-- Express the changed full held position law in the actual fine
subroute chart. Its exterior is the physical projection of the original
full held law, with the local tilted conditional supplying the new
positions. -/
theorem warmTransportOrderedSubroute_map_resampling
    (a : Held) (π Q : Measure (I → X)) [IsFiniteMeasure π]
    (κ : Kernel (s.WarmTransportOrderedHeld t route hRoute) (Fin (m + 1) → X)) [IsSFiniteKernel κ] :
    let h (out : {i : I // i ∉ S} → X) :=
      (ER ((EA).symm (a, (split).symm (out, fun _ ↦ 0)))).1
    let hh : Measurable h := (((ER).measurable.comp ((EA).symm.measurable.comp
      (measurable_const.prodMk ((split).symm.measurable.comp (measurable_id.prodMk measurable_const))))).fst)
    let ξ := π.map (Prod.fst ∘ split)
    Q.map split = ξ ⊗ₘ κ.comap h hh →
    (Q.map (fun u ↦ (EA).symm (a, u))).map ER =
      (π.map (fun u ↦ (ER ((EA).symm (a, u))).1)) ⊗ₘ κ := by
  intro h hh ξ hQ
  let read (v : I → X) := (ER ((EA).symm (a, v))).1
  have hRead : read = h ∘ Prod.fst ∘ split := by
    funext u
    have hu := s.warmTransportOrderedSubroute_reconstruct t all hAll ordered hRoute a (split u).1
      (split u).2 (fun _ ↦ 0)
    have hArg := congrArg (fun z ↦ (ER z).1) hu
    change (ER ((EA).symm (a, (split).symm (split u)))).1 =
      (ER ((ER).symm (h (split u).1, (split u).2))).1 at hArg
    change (ER ((EA).symm (a, u))).1 = h (split u).1
    simpa only [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply] using hArg
  let E : ({i : I // i ∉ S} → X) × (Fin (m + 1) → X) →
      s.WarmTransportOrderedHeld t route hRoute × (Fin (m + 1) → X) := Prod.map h id
  have hE : Measurable E := hh.prodMap measurable_id
  have hReconstruct : ER ∘ (fun v : I → X ↦ (EA).symm (a, v)) = E ∘ split := by
    funext u
    have hu := s.warmTransportOrderedSubroute_reconstruct t all hAll ordered hRoute a (split u).1
      (split u).2 (fun _ ↦ 0)
    have hArg := congrArg ER hu
    change ER ((EA).symm (a, (split).symm (split u))) =
      ER ((ER).symm (h (split u).1, (split u).2)) at hArg
    change ER ((EA).symm (a, u)) = (h (split u).1, (split u).2)
    simpa only [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply] using hArg
  have hξ : π.map read = ξ.map h := by
    rw [hRead, ← Measure.map_map hh (measurable_fst.comp (split).measurable)]
  have hEA : Measurable (fun v : I → X ↦ (EA).symm (a, v)) :=
    (EA).symm.measurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map (ER).measurable hEA, hReconstruct, ← Measure.map_map hE (split).measurable, hQ]
  change ((ξ ⊗ₘ κ.comap h hh).map E) = (π.map read) ⊗ₘ κ
  rw [hξ]
  ext B hB
  rw [Measure.map_apply hE hB, Measure.compProd_apply (hE hB), Measure.compProd_apply hB,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hh]
  apply lintegral_congr
  intro y
  rw [Kernel.comap_apply]
  rfl

/-- The physical outside marginal in route order is the original
Gibbs exterior measure. -/
theorem deletionExteriorMeasure_eq_map_orderedRoute_fst
    {W : (I → X) → ℝ} (hW : Measurable W) (hW₀ : ∀ u, 0 ≤ W u)
    (hWI : Integrable W (Measure.pi (fun _ : I ↦ (volume : Measure X)))) :
    let ρ := Measure.pi (fun _ : I ↦ (volume : Measure X))
    let μC := Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure X))
    let μS := Measure.pi (fun _ : S ↦ (volume : Measure X))
    let splitS := splitConfinedGroups (fun _ : I ↦ X) S
    let π := ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u))
    π.map (Prod.fst ∘ split) = deletionExteriorMeasure μC μS (W ∘ splitS.symm) := by
  intro ρ μC μS splitS π
  change π.map (Prod.fst ∘ splitS) = _
  rw [← Measure.map_map measurable_fst splitS.measurable]
  have hSplit := deletionExteriorMeasure_compProd_eq_map_splitConfinedGroups S (fun _ : I ↦ (volume : Measure X))
    hW hW₀ hWI
  change deletionExteriorMeasure μC μS (W ∘ splitS.symm) ⊗ₘ
    deletionExteriorConditional μS (W ∘ splitS.symm) = π.map splitS at hSplit
  rw [← hSplit]
  exact deletionExteriorMeasure_compProd_map_fst μC μS (hW.comp splitS.symm.measurable)
    (fun z ↦ hW₀ (splitS.symm z)) (deletionExteriorMeasure_ae_partition_pos μC μS
      (hW.comp splitS.symm.measurable) (fun z ↦ hW₀ (splitS.symm z)))

/-- Any common physical naming kernel reads the same measure whether it
is applied to the full threshold-tilted Gibbs law or after projecting to
the fine route exterior and running its local resampling readout. -/
theorem warmTransportOrderedSubroute_bind_resampling
    {Y : Type*} [MeasurableSpace Y]
    (a : Held) (π Q : Measure (I → X)) [IsFiniteMeasure π]
    (κ : Kernel (s.WarmTransportOrderedHeld t route hRoute) (Fin (m + 1) → X)) [IsSFiniteKernel κ]
    (J : Kernel (s.PhysicalFreezeBranchRecord t.frozen) Y)
    (L : Kernel (s.WarmTransportOrderedHeld t route hRoute) Y) :
    let ξ := π.map (fun u ↦ (ER ((EA).symm (a, u))).1)
    (Q.map (fun u ↦ (EA).symm (a, u))).map ER = ξ ⊗ₘ κ →
    (∀ᵐ z ∂ξ, L z = J ∘ₘ (κ z).map (fun u ↦ (ER).symm (z, u))) →
    J ∘ₘ Q.map (fun u ↦ (EA).symm (a, u)) = L ∘ₘ ξ := by
  intro ξ hQ hL
  have hRestore : Q.map (fun u ↦ (EA).symm (a, u)) = (ξ ⊗ₘ κ).map (ER).symm := by
    rw [← hQ, Measure.map_map (ER).symm.measurable (ER).measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
  ext B hB
  have hJ : Measurable (fun z : s.WarmTransportOrderedHeld t route hRoute × (Fin (m + 1) → X) ↦
      J ((ER).symm z) B) := (J.measurable_coe hB).comp (ER).symm.measurable
  rw [Measure.bind_apply hB J.aemeasurable, Measure.bind_apply hB L.aemeasurable, hRestore,
    lintegral_map (J.measurable_coe hB) (ER).symm.measurable,
    Measure.lintegral_compProd hJ]
  apply lintegral_congr_ae
  filter_upwards [hL] with z hz
  have hSec : Measurable (fun u : Fin (m + 1) → X ↦ (ER).symm (z, u)) :=
    (ER).symm.measurable.comp measurable_prodMk_left
  rw [hz, Measure.bind_apply hB J.aemeasurable, lintegral_map (J.measurable_coe hB) hSec]

end
end BoseEinstein.OpenArmWholePeriodStitch
