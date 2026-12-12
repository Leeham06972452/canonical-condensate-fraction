import BoseEinstein.WarmTransportGlobalHeldNamedDeletion

/-! The original named terminal weights equal the ordered physical terminal means. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ}
  (a : WarmTransportClosedBranch b) (i : WarmTransportReservedSelection b T k a)
  (j : (warmTransportClosedStitch b T k a).WarmTransportNonemptyRetainedIndex
    (warmTransportReservedTag b T k a i))

local notation "X" => Torus b.side
local notation "B" => WarmTransportClosedBranch b
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "I[" a "]" => WarmTransportReservedSelection b T k a

local notation "s" => st[a]
local notation "t" => warmTransportReservedTag b T k a i
local notation "F" => (t).frozen
local notation "C" => (s).PhysicalFreezeBranchRecord F
local notation "Name" => WarmTransportMovingNamedRoots a i
local notation "Index" => (s).WarmTransportNonemptyRetainedIndex t

local notation "order" => (s).warmTransportRefinementOrder t j
local notation "hRoot" => (s).warmTransportRefinementOrder_noRoot t j
local notation "hFrozen" => (s).warmTransportRefinementOrder_disjoint t j
local notation "Held" => (s).WarmTransportRefinedHeld t (some j)
local notation "L" => Fin (j.val.card - 1 + 1)
local notation "Pos" => (L) → X
local notation "E" => (s).warmTransportOrderedClosedRoute t order hRoot
local notation "S[" r "," sites "]" => (s).warmTransportClosedRetainedStratum t r sites j.val
local notation "keep[" r "," sites "]" => (s).warmTransportClosedRetainedHeldEvent t order hRoot r sites
local notation "hit[" r "," home "," U "]" => warmTransportHeldNamedHit r home U a i j
local notation "orderedHit[" home "," U "]" => (s).warmTransportHeldEndpointHit t order hRoot hFrozen home U
local notation "label[" home "]" => (s).warmTransportOrderedHomeLabels t order hRoot hFrozen home

private theorem mem_warmTransportHeldNamedHit_iff_ordered (r : ℝ) (home sites U : Set X)
    (n : Name) (l : L) (hn : n.val.val.val = order l) (z : C) (hz : z ∈ S[r,sites]) :
    E z ∈ hit[r,home,U] n ↔ E z ∈ orderedHit[home,U] l := by
  have hStratum : (s).warmTransportRetainedMovingSet t r sites z.1.1 = deletionOrderedRouteSupport order := by
    rw [(s).warmTransportRefinementOrder_support t j]
    exact hz
  have hLabel := (s).mem_warmTransportOrderedHomeLabels_iff_retained t order hRoot hFrozen
    r home sites z hStratum l
  have hEnd : ((E) z).2 l = (s).physicalFreezeEnds z.1 (order l) 0 := by
    erw [(s).warmTransportOrderedClosedRoute_position t order hRoot z l]
    simp only [OpenArmWholePeriodStitch.physicalFreezeEnds, OpenArmWholePeriodStitch.freezeMarkPosition,
      OpenArmWholePeriodStitch.projectLiftedExterior, (s).freezePins_eq_exposed]
    rfl
  rw [warmTransportHeldNamedHit, Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
  change z ∈ (s).warmTransportClosedTerminalEvent F r home U n.val.val ↔
    l ∈ label[home] ((E) z).1 ∧ ((E) z).2 l ∈ U
  rw [hLabel, hEnd, ← hn]
  let m := n.val.val.val
  let mF := n.val.val.property
  let u (d : Fin 2) : RemainingArm F := ⟨(m, d), mF⟩
  have hm : m ≠ (t).root := by
    intro he
    exact n.property (Subtype.ext (Subtype.ext he))
  change ((s).physicalFreezeEnds z.1 m 0 ∈ U ∧
    (s).observedFreezeAnchor F z.1.1 (u 0) ∈ home ∧
    torusDistance b.side ((s).observedFreezeAnchor F z.1.1 (u 0)) ((s).observedFreezeAnchor F z.1.1 (u 1)) ≤ r) ↔
    m ∈ (s).warmTransportRetainedMovingSet t r home z.1.1 ∧ (s).physicalFreezeEnds z.1 m 0 ∈ U
  constructor
  · rintro ⟨hU, hHome, hNear⟩
    refine ⟨?_, hU⟩
    unfold OpenArmWholePeriodStitch.warmTransportRetainedMovingSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mF, hm, n.val.property, hHome, hNear⟩
  · rintro ⟨hMem, hU⟩
    unfold OpenArmWholePeriodStitch.warmTransportRetainedMovingSet at hMem
    obtain ⟨_, _, _, hHome, hNear⟩ := (Finset.mem_filter.mp hMem).2
    exact ⟨hU, hHome, hNear⟩

private theorem warmTransportNamedHit_mem_retained (r : ℝ) {home sites U : Set X}
    (hSubset : home ⊆ sites) (n : Name) (z : C) (hz : E z ∈ hit[r,home,U] n) :
    n.val.val.val ∈ (s).warmTransportRetainedMovingSet t r sites z.1.1 := by
  rw [warmTransportHeldNamedHit, Set.mem_preimage, MeasurableEquiv.symm_apply_apply] at hz
  have hn : n.val.val.val ≠ (t).root := fun he ↦ n.property (Subtype.ext (Subtype.ext he))
  unfold OpenArmWholePeriodStitch.warmTransportRetainedMovingSet
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n.val.val.property, hn, n.val.property, hSubset hz.2.1, hz.2.2⟩

private def warmTransportOrderedRetainedNameEquiv (r : ℝ) (sites : Set X) (z : C) (hz : z ∈ S[r,sites]) :
    L ≃ {n : Name // n.val.val.val ∈ j.val} := by
  let f (l : L) : {n : Name // n.val.val.val ∈ j.val} := by
    have hJ : order l ∈ j.val := by
      exact (congrArg (fun J : Finset (s).Active ↦ order l ∈ J) ((s).warmTransportRefinementOrder_support t j)).mp
        (deletionOrderedRouteLabels order l).property
    have hMem : order l ∈ (s).warmTransportRetainedMovingSet t r sites z.1.1 := by
      rw [show (s).warmTransportRetainedMovingSet t r sites z.1.1 = j.val from hz]
      exact hJ
    let h := (Finset.mem_filter.mp hMem).2
    exact ⟨⟨⟨⟨order l, h.choose⟩, h.choose_spec.2.1⟩,
      fun he ↦ h.choose_spec.1 (congrArg (fun n ↦ n.val.val) he)⟩, hJ⟩
  have hRead (l : L) : (f l).val.val.val.val = order l := rfl
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro l l' h
    have h' := congrArg (fun n : {n : Name // n.val.val.val ∈ j.val} ↦ n.val.val.val.val) h
    rw [hRead, hRead] at h'
    exact (order).injective h'
  · intro ⟨n, hn⟩
    rw [← (s).warmTransportRefinementOrder_support t j] at hn
    obtain ⟨l, _, h⟩ := Finset.mem_map.mp hn
    refine ⟨l, Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_)))⟩
    exact (hRead l).trans h

set_option maxHeartbeats 3700000 in
/-- On the held event of its stratum, the sum of the exact original-name
hit probabilities is precisely the ordered physical Gibbs terminal mean. -/
theorem deletionLabelWeight_warmTransportHeldNamedHit_eq_ordered (r : ℝ) {home sites U : Set X}
    (hSubset : home ⊆ sites) (κ : Kernel Held Pos) [IsMarkovKernel κ] (d : ℝ) (e : Held)
    (he : e ∈ keep[r,sites]) :
    deletionLabelWeight (warmTransportHitEndpointWeight κ (hit[r,home,U]) d) e =
      (∑ l ∈ label[home] e, (κ e).real {u | u l ∈ U}) / d := by
  let e₀ := E
  have hS (u : Pos) : e₀.symm (e, u) ∈ S[r,sites] := by
    have hh : e₀.symm (e, u) ∈ e₀ ⁻¹' (Prod.fst ⁻¹' keep[r,sites]) := by
      change (e₀ (e₀.symm (e, u))).1 ∈ keep[r,sites]
      rw [e₀.apply_symm_apply]
      exact he
    have hPre := (s).preimage_warmTransportClosedRetainedHeldEvent t order hRoot r sites
    change _ = e₀ ⁻¹' (Prod.fst ⁻¹' keep[r,sites]) at hPre
    rw [← hPre] at hh
    exact hh.trans ((s).warmTransportRefinementOrder_support t j)
  let chooseNames := warmTransportOrderedRetainedNameEquiv a i j r sites (e₀.symm (e, fun _ ↦ 0)) (hS _)
  let f (n : Name) := warmTransportHitEndpointWeight κ (hit[r,home,U]) d n e
  let g (l : L) := warmTransportHitEndpointWeight κ (orderedHit[home,U]) d l e
  have hZero (n : Name) (hn : n.val.val.val ∉ j.val) : f n = 0 := by
    have hEmpty : Prod.mk e ⁻¹' hit[r,home,U] n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hh : e₀ (e₀.symm (e, u)) ∈ hit[r,home,U] n := by
        rw [e₀.apply_symm_apply]
        exact hu
      have hMem := warmTransportNamedHit_mem_retained a i j r hSubset n (e₀.symm (e, u)) hh
      exact hn ((hS u) ▸ hMem)
    change (κ e).real (Prod.mk e ⁻¹' hit[r,home,U] n) / d = _
    simp only [hEmpty, Measure.real_def, measure_empty, ENNReal.toReal_zero, zero_div]
  have hWeight (l : L) : f (chooseNames l).val = g l := by
    have hName : (chooseNames l).val.val.val.val = order l := rfl
    have hHit : Prod.mk e ⁻¹' hit[r,home,U] (chooseNames l).val = Prod.mk e ⁻¹' orderedHit[home,U] l := by
      ext u
      have hh := mem_warmTransportHeldNamedHit_iff_ordered a i j r home sites U (chooseNames l).val l hName
        (e₀.symm (e, u)) (hS u)
      change e₀ (e₀.symm (e, u)) ∈ hit[r,home,U] (chooseNames l).val ↔
        e₀ (e₀.symm (e, u)) ∈ orderedHit[home,U] l at hh
      rw [e₀.apply_symm_apply] at hh
      exact hh
    change (κ e).real (Prod.mk e ⁻¹' hit[r,home,U] (chooseNames l).val) / d =
      (κ e).real (Prod.mk e ⁻¹' orderedHit[home,U] l) / d
    rw [hHit]
  rw [← (s).deletionLabelWeight_warmTransportHeldEndpointHit t order hRoot hFrozen κ home U d e]
  change (∑ n, f n) = ∑ l, g l
  calc
    _ = ∑ n : {n : Name // n.val.val.val ∈ j.val}, f n.val := by
      rw [← Finset.subtype_univ (p := fun n : Name ↦ n.val.val.val ∈ j.val),
        Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun n _ ↦ by
        by_cases hn : n.val.val.val ∈ j.val
        · rw [ite_eq_left hn]
        · rw [ite_eq_right hn, hZero n hn])
    _ = ∑ l, f (chooseNames l).val := (chooseNames.sum_comp (fun n ↦ f n.val)).symm
    _ = _ := Finset.sum_congr rfl (fun l _ ↦ hWeight l)

/-- The equality of the name and physical weights holds almost everywhere
under the actual raw held marginal. -/
theorem ae_deletionLabelWeight_warmTransportHeldNamedHit_eq_ordered
    (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (q d : ℝ) {home sites U : Set X}
    (hSites : MeasurableSet sites) (hSubset : home ⊆ sites) (κ : Kernel Held Pos) [IsMarkovKernel κ] :
    ∀ᵐ e ∂(s).warmTransportHeldFibreMeasure t r sites
        (warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i) (some j),
      deletionLabelWeight (warmTransportHitEndpointWeight κ (hit[r,home,U]) d) e =
        (∑ l ∈ label[home] e, (κ e).real {u | u l ∈ U}) / d := by
  filter_upwards [ae_mem_warmTransportReservedHeldFibreMeasure b T k r hSites a i j
    (warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i)] with e he
  exact deletionLabelWeight_warmTransportHeldNamedHit_eq_ordered a i j r hSubset κ d e he

end
end BoseEinstein
