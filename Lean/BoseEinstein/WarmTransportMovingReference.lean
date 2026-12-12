import BoseEinstein.WarmTransportMovingExposed

/-! The actual warm exterior and frozen prior splits independently of moving positions. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private rootRemovedExteriorKernel rootRemovedFrozenKernel
  from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

private theorem warm_moveIndependentMiddle_preserving {D A B C : Type*}
    [MeasurableSpace D] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (e : D ≃ᵐ A × B) (ν : Measure D) [SigmaFinite ν] (νA : Measure A) [SigmaFinite νA]
    (νB : Measure B) [SigmaFinite νB] (he : MeasurePreserving e ν (νA.prod νB))
    (K : Kernel D C) [IsFiniteKernel K] (J : Kernel A C) [IsFiniteKernel J]
    (hK : ∀ a b, K (e.symm (a, b)) = J a) :
    MeasurePreserving ((e.prodCongr (MeasurableEquiv.refl C)).trans moveIndependentMiddle)
      (ν ⊗ₘ K) ((νA ⊗ₘ J).prod νB) := by
  have hComap : K.comap e.symm e.symm.measurable = J.comap Prod.fst measurable_fst := by
    ext p : 1
    exact hK p.1 p.2
  have hMap : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl C)) (ν ⊗ₘ K)
      ((νA.prod νB) ⊗ₘ J.comap Prod.fst measurable_fst) := by
    refine ⟨(e.prodCongr (MeasurableEquiv.refl _)).measurable, ?_⟩
    rw [map_compProd_baseEquiv, he.map_eq, hComap]
  exact (moveIndependentMiddle_preserving νA νB J).comp hMap

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (hRoot : t.root ∉ G)

local notation "X" => Torus b.side
local notation "A" => (s.WarmTransportFixedExposed t G hRoot → X)
local notation "B" => (s.WarmTransportMovingExposed t G hRoot → X)
local notation "L" => s.ExteriorLiftArray
local notation "F" => t.frozen
local notation "Fz" => (FrozenArm F → s.FreezeArm)
local notation "split" => s.warmTransportSplitExposed t G hRoot

/-- The exterior lift stays with the fixed exposed data. -/
def warmTransportSplitExterior : s.RootRemovedExterior t.root ≃ᵐ (A × L) × B :=
  ((split).prodCongr (MeasurableEquiv.refl L)).trans moveIndependentMiddle

theorem warmTransportSplitExterior_symm_apply (a : A × L) (u : B) :
    (s.warmTransportSplitExterior t G hRoot).symm (a, u) = ((split).symm (a.1, u), a.2) := rfl

/-- The frozen lifts also stay with the fixed data. -/
def warmTransportSplitFreezeRecord : s.OpenRootFreezeRecord t.root F ≃ᵐ ((A × L) × Fz) × B :=
  (((s.warmTransportSplitExterior t G hRoot).prodCongr (MeasurableEquiv.refl Fz))).trans moveIndependentMiddle

theorem warmTransportSplitFreezeRecord_symm_apply (a : (A × L) × Fz) (u : B) :
    (s.warmTransportSplitFreezeRecord t G hRoot).symm (a, u) = (((split).symm (a.1.1, u), a.1.2), a.2) := rfl

set_option maxHeartbeats 600000 in
/-- On each fixed physical record, inserting the moving array is exactly
the simultaneous seam edit of the reference section. -/
theorem warmTransportSplitFreezeRecord_symm_eq_edit (a : (A × L) × Fz) (u : B) :
    (s.warmTransportSplitFreezeRecord t G hRoot).symm (a, u) =
      s.warmTransportEditRemainder t G (fun i ↦ u (s.warmTransportMovingExposedEquiv t G hRoot i))
        ((s.warmTransportSplitFreezeRecord t G hRoot).symm (a, fun _ ↦ 0)) := by
  let e := s.splitRootExposed t.root
  have h := s.insertRootExposed_warmTransportSplitExposed_edit t G hRoot a.1.1 u 0
  have h' := congrArg (fun p ↦ (e p).2) h
  have hEq : (split).symm (a.1.1, u) = (e (s.warmSeamEditExposed G
      (fun i ↦ u (s.warmTransportMovingExposedEquiv t G hRoot i))
      (e.symm (0, (split).symm (a.1.1, fun _ ↦ 0))))).2 := by
    rw [show (e (e.symm (0, (split).symm (a.1.1, u)))).2 = (split).symm (a.1.1, u) from
      congrArg Prod.snd (e.apply_symm_apply _)] at h'
    exact h'
  rw [s.warmTransportSplitFreezeRecord_symm_apply t G hRoot a u,
    s.warmTransportSplitFreezeRecord_symm_apply t G hRoot a (fun _ ↦ 0)]
  exact congrArg (fun a₀ ↦ ((a₀, a.1.2), a.2)) hEq

variable [Fintype s.Exposed] [Fintype s.Exterior]

local notation "νA" => (Measure.pi fun _ : s.WarmTransportFixedExposed t G hRoot ↦ (volume : Measure X))
local notation "νB" => (Measure.pi fun _ : s.WarmTransportMovingExposed t G hRoot ↦ (volume : Measure X))

/-- The exact exterior law determined by the fixed exposed positions. -/
private def warmTransportFixedExteriorKernel : Kernel A L :=
  (rootRemovedExteriorKernel s t.root).comap (fun a ↦ (split).symm (a, fun _ ↦ 0))
    ((split).symm.measurable.comp (measurable_id.prodMk measurable_const))

private instance : IsFiniteKernel (s.warmTransportFixedExteriorKernel t G hRoot) := by
  unfold warmTransportFixedExteriorKernel
  infer_instance

private def warmTransportFixedExteriorMeasure : Measure (A × L) :=
  νA ⊗ₘ s.warmTransportFixedExteriorKernel t G hRoot

private instance : IsFiniteMeasure (s.warmTransportFixedExteriorMeasure t G hRoot) := by
  unfold warmTransportFixedExteriorMeasure
  infer_instance

set_option maxHeartbeats 600000 in
theorem measurePreserving_warmTransportSplitExterior :
    MeasurePreserving (s.warmTransportSplitExterior t G hRoot) (s.rootRemovedExteriorMeasure t.root)
      ((s.warmTransportFixedExteriorMeasure t G hRoot).prod νB) := by
  refine warm_moveIndependentMiddle_preserving split (s.rootRemovedExposedVolume t.root) νA νB
    (s.measurePreserving_warmTransportSplitExposed t G hRoot) (rootRemovedExteriorKernel s t.root)
    (s.warmTransportFixedExteriorKernel t G hRoot) fun a u ↦ ?_
  simp only [warmTransportFixedExteriorKernel, rootRemovedExteriorKernel, Kernel.comap_apply]
  rw [s.insertRootExposed_warmTransportSplitExposed_edit t G hRoot a u 0,
    s.exteriorLiftKernel_warmSeamEditExposed]

private def warmTransportFixedFrozenKernel : Kernel (A × L) Fz :=
  (rootRemovedFrozenKernel s F t.root).comap
    (fun a ↦ (s.warmTransportSplitExterior t G hRoot).symm (a, fun _ ↦ 0))
    ((s.warmTransportSplitExterior t G hRoot).symm.measurable.comp (measurable_id.prodMk measurable_const))

private instance : IsFiniteKernel (s.warmTransportFixedFrozenKernel t G hRoot) := by
  unfold warmTransportFixedFrozenKernel
  infer_instance

/-- The physical reference after removing all changing free positions. -/
def warmTransportFixedFreezeRecordMeasure : Measure ((A × L) × Fz) :=
  s.warmTransportFixedExteriorMeasure t G hRoot ⊗ₘ s.warmTransportFixedFrozenKernel t G hRoot

instance : IsFiniteMeasure (s.warmTransportFixedFreezeRecordMeasure t G hRoot) := by
  unfold warmTransportFixedFreezeRecordMeasure
  infer_instance

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The actual root-removed frozen reference is the fixed-record measure
times independent torus volume for all moving free positions. -/
theorem measurePreserving_warmTransportSplitFreezeRecord (hFrozen : Disjoint G F) :
    MeasurePreserving (s.warmTransportSplitFreezeRecord t G hRoot) (s.rootRemovedFreezeRecordMeasure F t.root)
      ((s.warmTransportFixedFreezeRecordMeasure t G hRoot).prod νB) := by
  let _ : SigmaFinite (s.rootRemovedExteriorMeasure t.root) := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite (s.warmTransportFixedExteriorMeasure t G hRoot) := IsFiniteMeasure.toSigmaFinite _
  refine warm_moveIndependentMiddle_preserving (s.warmTransportSplitExterior t G hRoot)
    (s.rootRemovedExteriorMeasure t.root) (s.warmTransportFixedExteriorMeasure t G hRoot) νB
    (s.measurePreserving_warmTransportSplitExterior t G hRoot) (rootRemovedFrozenKernel s F t.root)
    (s.warmTransportFixedFrozenKernel t G hRoot) fun a u ↦ ?_
  simp only [warmTransportFixedFrozenKernel, rootRemovedFrozenKernel, Kernel.comap_apply,
    s.warmTransportSplitExterior_symm_apply t G hRoot, splitRootLiftedExterior_symm_apply]
  change Measure.pi (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val _) =
    Measure.pi (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val _)
  apply congrArg Measure.pi
  funext j
  rw [s.insertRootExposed_warmTransportSplitExposed_edit t G hRoot a.1 u 0]
  exact s.liftedFreezeArmKernel_warmSeamEditExposed_of_notMem G
    (fun i ↦ u (s.warmTransportMovingExposedEquiv t G hRoot i))
    ((s.splitRootExposed t.root).symm (0, (split).symm (a.1, fun _ ↦ 0)), a.2) j.val
    (fun hj ↦ Finset.disjoint_left.mp hFrozen hj j.property)

end
end BoseEinstein.OpenArmWholePeriodStitch
