import BoseEinstein.WarmTransportOrderedRouteErase
import BoseEinstein.DeletionTransportRouteComplement

/-! Matching physical survivor coordinates across the two warm route deletions. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot

/-- The selected positions as vertices of the original exposed array. -/
abbrev warmTransportRouteVertex : Fin (m + 1) ↪ s.Exposed :=
  mark.trans ⟨s.rootExposedVertex, rootExposedVertex_injective s⟩

local notation "v" => s.warmTransportRouteVertex mark
local notation "first" => s.RootRemovedFreezeRecord F (mark 0)
local notation "last" => s.RootRemovedFreezeRecord F (mark (Fin.last m))

/-- Match the surviving seam vertices and keep every exterior and frozen
lift in its original coordinate. -/
def warmTransportOrderedRouteComplement : first ≃ᵐ last :=
  ((MeasurableEquiv.piCongrLeft (fun _ : s.RootRemovedExposed (mark (Fin.last m)) ↦ X)
    (deletionRouteComplementEquiv v)).prodCongr (MeasurableEquiv.refl s.ExteriorLiftArray)).prodCongr
      (MeasurableEquiv.refl (FrozenArm F → s.FreezeArm))

local notation "R" => s.warmTransportOrderedRouteComplement t mark
local notation "erase" => s.warmTransportOrderedRouteErase t mark hRoot

set_option maxHeartbeats 1000000 in
/-- Both routes read the same surviving physical data. The successor carries
an edge's position after the first deletion and the predecessor after the last. -/
theorem warmTransportOrderedRouteComplement_erase (a : Held) (y : Fin m → X) :
    R (erase 0 (a, y)) = erase (Fin.last m) (a, y) := by
  let u : Fin (m + 1) → X := Fin.cons 0 y
  let w : Fin (m + 1) → X := Fin.snoc y 0
  let p := (E).symm (a, u)
  let q := (E).symm (a, w)
  have hP := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a u
  have hQ := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a w
  have hExtP : p.1.2 = a.1.1.2 := congrArg (fun d : s.OpenRootFreezeRecord t.root F × X ↦ d.1.1.2) hP
  have hExtQ : q.1.2 = a.1.1.2 := congrArg (fun d : s.OpenRootFreezeRecord t.root F × X ↦ d.1.1.2) hQ
  have hFrP : p.2 = a.1.2 := congrArg (fun d : s.OpenRootFreezeRecord t.root F × X ↦ d.1.2) hP
  have hFrQ : q.2 = a.1.2 := congrArg (fun d : s.OpenRootFreezeRecord t.root F × X ↦ d.1.2) hQ
  unfold warmTransportOrderedRouteErase
  rw [Fin.insertNth_zero', Fin.insertNth_last']
  refine Prod.ext (Prod.ext ?_ (hExtP.trans hExtQ.symm)) (hFrP.trans hFrQ.symm)
  let x : {j : s.Exposed // j ≠ v 0} → X := fun j ↦ p.1.1 j.val
  let z : {j : s.Exposed // j ≠ v (Fin.last m)} → X := fun j ↦ q.1.1 j.val
  have hRead (u' : Fin (m + 1) → X) (i : Fin (m + 1)) :
      ((E).symm (a, u')).1.1 (v i) = u' i := by
    have hz := s.warmTransportOrderedClosedRoute_position t mark hRoot ((E).symm (a, u')) i
    rw [(E).apply_symm_apply] at hz
    exact hz.symm
  have hMatch := deletionRouteComplementEquiv_readout_eq v x z
    (fun j hj ↦ s.warmTransportOrderedClosedRoute_symm_off_route t mark hRoot a u w j
      (fun i hi ↦ hj ⟨i, hi.symm⟩)) (fun i ↦ by
        change p.1.1 (v i.succ) = q.1.1 (v i.castSucc)
        rw [hRead u i.succ, hRead w i.castSucc]
        change Fin.cons (α := fun _ ↦ X) 0 y i.succ = Fin.snoc (α := fun _ ↦ X) y 0 i.castSucc
        rw [Fin.cons_succ, Fin.snoc_castSucc])
  funext j
  let e := deletionRouteComplementEquiv v
  obtain ⟨i, rfl⟩ := e.surjective j
  change (MeasurableEquiv.piCongrLeft (fun _ : {j : s.Exposed // j ≠ v (Fin.last m)} ↦ X) e)
    x (e i) = z (e i)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  exact (hMatch i).symm

/-- A test on the original physical remainder can be transported to
the other deletion by the survivor equivalence. -/
theorem warmTransportOrderedRouteComplement_readout {Y : Type*}
    (f : first → Y) (a : Held) (y : Fin m → X) :
    f (erase 0 (a, y)) = (f ∘ (R).symm) (erase (Fin.last m) (a, y)) := by
  rw [← s.warmTransportOrderedRouteComplement_erase t mark hRoot a y]
  exact congrArg f ((R).symm_apply_apply _).symm

end
end BoseEinstein.OpenArmWholePeriodStitch
