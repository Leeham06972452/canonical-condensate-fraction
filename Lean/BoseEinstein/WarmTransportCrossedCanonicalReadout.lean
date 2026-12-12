import BoseEinstein.WarmTransportCrossedEndpointLabelLaw

/-! Coordinates of the actual canonical endpoint readout on a fixed
physical crossing. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion
open private warmTransportCrossedOrbit_pairing from BoseEinstein.WarmTransportCrossedOrbitAggregate

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Names" => CanonicalFreeMarks D ≃ In
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k s t
local notation "hFree" => OpenArmWholePeriodStitch.active_of_not_mem_recordedNames s t
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "named[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitNamed p cross n
local notation "st[" q "]" => WholePeriodCanonicalRawBranch.crossedStitch p (q).1 (q).2
local notation "tag[" q "]" => WholePeriodCanonicalRawBranch.crossedTag p (q).1 (q).2
local notation "P[" cross "]" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord st[base[cross]] F
local notation "o[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRead p cross n
local notation "hcross[" cross "," n "]" =>
  WholePeriodCanonicalRawBranch.crossedStitch_closure_eq_of_pairing p
    (base[cross]).1 (named[cross,n]).1 (base[cross]).2 (named[cross,n]).2
    (warmTransportCrossedOrbit_pairing p cross n)

/-- The exposed position at one original-label index of the canonical
remainder comes from this physical vertex of the crossing. -/
def warmTransportCrossedCanonicalExposedIndex (cross : In ≃ Out) (n : Names)
    (u : (s).RootRemovedExposed root) : (st[base[cross]]).Exposed :=
  (p.warmTransportCrossedOrbitExposedEquiv (base[cross]).1 (named[cross,n]).1
    (base[cross]).2 (named[cross,n]).2 hcross[cross,n]).symm
      ((s).canonicalFibreRootRemovedExposedEquiv D (named[cross,n]).1 (named[cross,n]).2 hFree root u).val

theorem warmTransportCrossedCanonicalExposedIndex_val (cross : In ≃ Out) (n : Names)
    (u : (s).RootRemovedExposed root) :
    (p.warmTransportCrossedCanonicalExposedIndex cross n u).val =
      (s).canonicalFibreVertexRename D (named[cross,n]).1 u.val.val := rfl

/-- The original phase-zero address follows the free-name assignment
and every other phase-zero address stays in its original leg. -/
theorem warmTransportCrossedCanonicalExposedIndex_phaseZero (cross : In ≃ Out) (n : Names)
    (u : (s).RootRemovedExposed root) (i : Fin b.particles) (hi : u.val.val = (true, i)) :
    (p.warmTransportCrossedCanonicalExposedIndex cross n u).val =
      (true, (named[cross,n]).1.val.symm ((p).1 i)) := by
  rw [p.warmTransportCrossedCanonicalExposedIndex_val cross n u, hi]
  rfl

theorem warmTransportCrossedCanonicalExposedIndex_phaseOne (cross : In ≃ Out) (n : Names)
    (u : (s).RootRemovedExposed root) (i : Fin b.particles) (hi : u.val.val = (false, i)) :
    (p.warmTransportCrossedCanonicalExposedIndex cross n u).val = (false, i) := by
  rw [p.warmTransportCrossedCanonicalExposedIndex_val cross n u, hi]
  rfl

theorem warmTransportCrossedCanonicalExposedIndex_free (cross : In ≃ Out) (n : Names)
    (u : (s).RootRemovedExposed root) (i : Fin b.particles) (hi : u.val.val = (true, i))
    (hFreeName : (p).1 i ∉ D) :
    p.warmTransportCrossedCanonicalExposedIndex cross n u =
      p.warmTransportCrossedSeam (base[cross]).1 (base[cross]).2 (n ⟨(p).1 i, hFreeName⟩) := by
  apply Subtype.ext
  let K := canonicalFreeAssignmentPairNames D p.1 p.2.1
  let a := (named[cross,n]).1
  let c := (named[cross,n]).2
  let j : CanonicalFreeMarks D := ⟨(p).1 i, hFreeName⟩
  have hn : ((K) (a,c)).2 = n := congrArg Prod.snd ((K).apply_symm_apply (cross,n))
  have hCoord : (n j).val = a.val.symm j.val := by
    rw [← hn]
    exact canonicalFreeAssignmentPairNames_incoming D p.1 p.2.1 a c j
  exact (p.warmTransportCrossedCanonicalExposedIndex_phaseZero cross n u i hi).trans
    (congrArg (Prod.mk true) hCoord.symm)

theorem warmTransportCrossedCanonicalExposedIndex_recorded (cross : In ≃ Out) (n : Names)
    (u : (s).RootRemovedExposed root) (i : Fin b.particles) (hi : u.val.val = (true, i))
    (hRecorded : (p).1 i ∈ D) :
    (p.warmTransportCrossedCanonicalExposedIndex cross n u).val = (true, i) := by
  have h := (named[cross,n]).1.property ((p).1 i) hRecorded
  exact (p.warmTransportCrossedCanonicalExposedIndex_phaseZero cross n u i hi).trans
    (congrArg (Prod.mk true) (h.trans ((p).1.symm_apply_apply i)))

/-- Exterior half-legs retain their original elementary address. -/
def warmTransportCrossedCanonicalExteriorIndex (cross : In ≃ Out) (n : Names)
    (u : (s).Exterior) : (st[base[cross]]).Exterior :=
  (p.warmTransportCrossedOrbitExteriorEquiv (base[cross]).1 (named[cross,n]).1
    (base[cross]).2 (named[cross,n]).2 hcross[cross,n]).symm
      ((s).canonicalFibreExteriorEquiv D (named[cross,n]).1 (named[cross,n]).2 hFree u)

theorem warmTransportCrossedEndpointNameRead_exposed (cross : In ≃ Out) (n : Names)
    (z : P[cross]) (u : (s).RootRemovedExposed root) :
    (p.warmTransportCrossedEndpointNameRead cross n z).1.1 u =
      z.1.1 (p.warmTransportCrossedCanonicalExposedIndex cross n u) := by
  let a := (named[cross,n]).1
  let c := (named[cross,n]).2
  let S := st[(a,c)]
  let τ := tag[(a,c)]
  let arr := S.splitRootFreezeRecord τ.frozen τ.root (o[cross,n] z)
  let E := (s).canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree root F
  let e := (s).canonicalFibreRootRemovedExposedEquiv D a c hFree root
  let Q := p.warmTransportCrossedOrbitExposedEquiv (base[cross]).1 a (base[cross]).2 c hcross[cross,n]
  let U : (st[base[cross]]).Exposed := Q.symm (e u).val
  let v := E.symm arr.1
  have hRead : (E v).1.1 (e u) = v.1.1 u := by
    change (MeasurableEquiv.piCongrLeft (fun _ : S.RootRemovedExposed τ.root ↦ X) e) v.1.1 (e u) = _
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ X) e v.1.1 u
  have hInv := congrArg (fun q : S.RootRemovedFreezeRecord F τ.root ↦ q.1.1 (e u)) (E.apply_symm_apply arr.1)
  have hOrbit := p.warmTransportCrossedOrbit_exposed (base[cross]).1 a (base[cross]).2 c
    hcross[cross,n] z.1 U
  have hQ : Q U = (e u).val := Q.apply_symm_apply _
  have hPhys : (o[cross,n] z).1.1 (e u).val = z.1.1 U :=
    (congrArg (o[cross,n] z).1.1 hQ).symm.trans hOrbit
  exact hRead.symm.trans (hInv.trans hPhys)

theorem warmTransportCrossedEndpointNameRead_exterior (cross : In ≃ Out) (n : Names)
    (z : P[cross]) (u : (s).Exterior) :
    (p.warmTransportCrossedEndpointNameRead cross n z).1.2 u =
      z.1.2 (p.warmTransportCrossedCanonicalExteriorIndex cross n u) := by
  let a := (named[cross,n]).1
  let c := (named[cross,n]).2
  let S := st[(a,c)]
  let τ := tag[(a,c)]
  let arr := S.splitRootFreezeRecord τ.frozen τ.root (o[cross,n] z)
  let E := (s).canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree root F
  let e := (s).canonicalFibreExteriorEquiv D a c hFree
  let Q := p.warmTransportCrossedOrbitExteriorEquiv (base[cross]).1 a (base[cross]).2 c hcross[cross,n]
  let U : (st[base[cross]]).Exterior := Q.symm (e u)
  let v := E.symm arr.1
  have hRead : (E v).1.2 (e u) = v.1.2 u := by
    change (MeasurableEquiv.piCongrLeft (fun _ : S.Exterior ↦ OpenArmPinnedSample) e) v.1.2 (e u) = _
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ OpenArmPinnedSample) e v.1.2 u
  have hInv := congrArg (fun q : S.RootRemovedFreezeRecord F τ.root ↦ q.1.2 (e u)) (E.apply_symm_apply arr.1)
  have hOrbit := p.warmTransportCrossedOrbit_exteriorLift (base[cross]).1 a (base[cross]).2 c
    hcross[cross,n] z.1 U
  have hQ : Q U = e u := Q.apply_symm_apply _
  have hPhys : (o[cross,n] z).1.2 (e u) = z.1.2 U :=
    (congrArg (o[cross,n] z).1.2 hQ).symm.trans hOrbit
  exact hRead.symm.trans (hInv.trans hPhys)

theorem warmTransportCrossedCanonicalExteriorIndex_val (cross : In ≃ Out) (n : Names) (u : (s).Exterior) :
    (p.warmTransportCrossedCanonicalExteriorIndex cross n u).val = u.val := rfl

theorem warmTransportCrossedEndpointNameRead_frozen (cross : In ≃ Out) (n : Names)
    (z : P[cross]) : (p.warmTransportCrossedEndpointNameRead cross n z).2 = z.2 := rfl

end
end BoseEinstein.WholePeriodCanonicalRawBranch
