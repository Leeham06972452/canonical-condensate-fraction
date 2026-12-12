import BoseEinstein.WarmTransportOrderedClosedRoute
import BoseEinstein.DeletionTransportRouteDeletionCoordinates

/-! The actual tagged deletion reads only the held record and surviving route slots. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute

noncomputable section

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "Y" => s.OpenRootFreezeRecord t.root F
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "I" => warmTransportOrderedIndex s t mark hRoot
local notation "index" => s.warmTransportMovingIndex t G hRoot

set_option maxHeartbeats 1000000 in
theorem warmTransportOrderedClosedRoute_symm_off_route
    (a : Held) (u w : Fin (m + 1) → X) (j : s.Exposed)
    (hj : ∀ i, j ≠ s.rootExposedVertex (mark i)) :
    ((E).symm (a, u)).1.1 j = ((E).symm (a, w)).1.1 j := by
  have hU := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a u
  have hW := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a w
  by_cases he : j = s.rootExposedVertex t.root
  · have hu := congrArg Prod.snd hU
    have hw := congrArg Prod.snd hW
    change ((E).symm (a, u)).1.1 (s.rootExposedVertex t.root) = a.2 at hu
    change ((E).symm (a, w)).1.1 (s.rootExposedVertex t.root) = a.2 at hw
    rw [he, hu, hw]
  · let d : s.RootRemovedExposed t.root := ⟨j, he⟩
    have hd : d ∉ Set.range index := by
      rintro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (deletionOrderedRouteLabels mark).surjective g
      exact hj i ((congrArg Subtype.val hg).symm.trans
        (congrArg (s.rootExposedVertex ∘ Subtype.val) hi.symm))
    let e : s.WarmTransportFixedExposed t G hRoot := ⟨d, hd⟩
    have hRead (z : Fin (m + 1) → X) : ((E).symm (a, z)).1.1 j = a.1.1.1 e := by
      have h := congrArg (fun p : Y × X ↦ p.1.1.1 d)
        (s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a z)
      rw [s.warmTransportSplitFreezeRecord_symm_apply] at h
      exact h.trans (s.warmTransportSplitExposed_symm_fixed t G hRoot a.1.1.1 (z ∘ (I).symm) e)
    exact (hRead u).trans (hRead w).symm

set_option maxHeartbeats 1000000 in
/-- Changing only the deleted endpoint leaves the physical remainder intact. -/
theorem warmTransportOrderedRoute_removed_eq (a : Held) (i : Fin (m + 1))
    (u w : Fin (m + 1) → X) (h : ∀ j, j ≠ i → u j = w j) :
    (s.splitRootFreezeRecord F (mark i) ((E).symm (a, u))).1 =
      (s.splitRootFreezeRecord F (mark i) ((E).symm (a, w))).1 := by
  let p := (E).symm (a, u)
  let q := (E).symm (a, w)
  have hP := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a u
  have hQ := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a w
  have hExtP : p.1.2 = a.1.1.2 := congrArg (fun d : Y × X ↦ d.1.1.2) hP
  have hExtQ : q.1.2 = a.1.1.2 := congrArg (fun d : Y × X ↦ d.1.1.2) hQ
  have hFrP : p.2 = a.1.2 := congrArg (fun d : Y × X ↦ d.1.2) hP
  have hFrQ : q.2 = a.1.2 := congrArg (fun d : Y × X ↦ d.1.2) hQ
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (hExtP.trans hExtQ.symm)) (hFrP.trans hFrQ.symm)
  change p.1.1 j.val = q.1.1 j.val
  by_cases hj : ∃ l, j.val = s.rootExposedVertex (mark l)
  · obtain ⟨l, hl⟩ := hj
    have hn : l ≠ i := fun he ↦ j.property (hl.trans (congrArg (s.rootExposedVertex ∘ mark) he))
    have hRead (z : Fin (m + 1) → X) :
        ((E).symm (a, z)).1.1 (s.rootExposedVertex (mark l)) = z l := by
      have hZ := s.warmTransportOrderedClosedRoute_position t mark hRoot ((E).symm (a, z)) l
      rw [(E).apply_symm_apply] at hZ
      exact hZ.symm
    rw [hl]
    exact (hRead u).trans ((h l hn).trans (hRead w).symm)
  · exact s.warmTransportOrderedClosedRoute_symm_off_route t mark hRoot a u w j.val
      (fun l he ↦ hj ⟨l, he⟩)

/-- Reconstruct the physical remainder from the coordinates that survive
deletion. The inserted value disappears upon deleting its mark. -/
def warmTransportOrderedRouteErase (i : Fin (m + 1)) (p : Held × (Fin m → X)) :
    s.RootRemovedFreezeRecord F (mark i) :=
  (s.splitRootFreezeRecord F (mark i) ((E).symm (p.1, i.insertNth 0 p.2))).1

theorem measurable_warmTransportOrderedRouteErase (i : Fin (m + 1)) :
    Measurable (s.warmTransportOrderedRouteErase t mark hRoot i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) i
  exact ((s.splitRootFreezeRecord F (mark i)).measurable.comp
    ((E).symm.measurable.comp
      (measurable_fst.prodMk (e.symm.measurable.comp (measurable_const.prodMk measurable_snd))))).fst

/-- Ordered erasure agrees with actually splitting off the original
distinguished physical mark. -/
theorem warmTransportOrderedRouteErase_eq (i : Fin (m + 1)) (p : C) :
    s.warmTransportOrderedRouteErase t mark hRoot i ((E p).1, fun j ↦ (E p).2 (i.succAbove j)) =
      (s.splitRootFreezeRecord F (mark i) p).1 := by
  unfold warmTransportOrderedRouteErase
  have hp : (E).symm (E p) = p := (E).symm_apply_apply p
  rw [← hp]
  simp only [MeasurableEquiv.apply_symm_apply]
  apply s.warmTransportOrderedRoute_removed_eq t mark hRoot
  intro j hj
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [Fin.insertNth_apply_succAbove]
  rfl

/-- An endpoint-restricted physical deletion can be carried out on the
actual ordered-route law, dropping only the matching coordinate. -/
theorem map_restrict_warmTransportOrderedRouteErase (P : Measure C) (i : Fin (m + 1))
    (U : Set X) (hU : MeasurableSet U) :
    (((P.map E).restrict {p | p.2 i ∈ U}).map
      (fun p ↦ s.warmTransportOrderedRouteErase t mark hRoot i (p.1, fun j ↦ p.2 (i.succAbove j)))) =
      (P.restrict {p | p.1.1 (s.rootExposedVertex (mark i)) ∈ U}).map
        (Prod.fst ∘ s.splitRootFreezeRecord F (mark i)) := by
  let ψ (p : Held × (Fin (m + 1) → X)) :=
    s.warmTransportOrderedRouteErase t mark hRoot i (p.1, fun j ↦ p.2 (i.succAbove j))
  have hψ : Measurable ψ := (s.measurable_warmTransportOrderedRouteErase t mark hRoot i).comp
    (measurable_fst.prodMk (Measurable.of_eval fun j ↦ (measurable_pi_apply (i.succAbove j)).comp measurable_snd))
  have hHit : MeasurableSet {p : Held × (Fin (m + 1) → X) | p.2 i ∈ U} :=
    ((measurable_pi_apply i).comp measurable_snd) hU
  change ((P.map E).restrict _).map ψ = _
  rw [Measure.restrict_map (E).measurable hHit, Measure.map_map hψ (E).measurable]
  rw [show (E) ⁻¹' {p | p.2 i ∈ U} = {p | p.1.1 (s.rootExposedVertex (mark i)) ∈ U} from by
    ext p
    exact Iff.of_eq (congrArg (fun x ↦ x ∈ U) (s.warmTransportOrderedClosedRoute_position t mark hRoot p i)),
    show ψ ∘ E = Prod.fst ∘ s.splitRootFreezeRecord F (mark i) from
      funext (s.warmTransportOrderedRouteErase_eq t mark hRoot i)]

end
end BoseEinstein.OpenArmWholePeriodStitch
