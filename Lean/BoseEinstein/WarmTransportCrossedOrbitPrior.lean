import BoseEinstein.WarmTransportCrossedRouteSupport

/-! Physical equality of the lifted priors on a fixed warm crossing. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory MarkedSegment Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private armStart armEnd armVertex armOffset exteriorStart exteriorEnd
  from BoseEinstein.OpenArmWholePeriodStitchFibres
open private exteriorHeat exteriorLiftOne exteriorLiftOne_apply
  from BoseEinstein.OpenArmWholePeriodExteriorLifts

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k) (a a' : p.Left) (c c' : p.Right)

local notation "s" => p.crossedStitch a c
local notation "s'" => p.crossedStitch a' c'

/-- The same exposed physical vertices occur throughout one crossing orbit. -/
def warmTransportCrossedOrbitExposedEquiv (h : (s).closure = (s').closure) : (s).Exposed ≃ (s').Exposed :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun j ↦ by
    change j ∈ wholePeriodArmJointComplement (s).closure k (s).Active ↔
      j ∈ wholePeriodArmJointComplement (s').closure k (s).Active
    rw [h])

/-- The same original exterior half-legs occur throughout one crossing orbit. -/
def warmTransportCrossedOrbitExteriorEquiv (h : (s).closure = (s').closure) : (s).Exterior ≃ (s').Exterior :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun j ↦ by
    change j ∈ wholePeriodExteriorSlots (s).closure k (s).Active ↔
      j ∈ wholePeriodExteriorSlots (s').closure k (s).Active
    rw [h])

local notation "eV[" h "]" => p.warmTransportCrossedOrbitExposedEquiv a a' c c' h
local notation "eL[" h "]" => p.warmTransportCrossedOrbitExteriorEquiv a a' c c' h
local notation "V[" h "]" => MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV[h]
local notation "L[" h "]" => MeasurableEquiv.piCongrLeft (fun _ : (s').Exterior ↦ OpenArmPinnedSample) eL[h]

/-- Reindexing by the same original physical vertex and leg addresses
identifies the actual lifted exterior coordinates. -/
def warmTransportCrossedOrbitLiftedEquiv (h : (s).closure = (s').closure) :
    (s).LiftedExterior ≃ᵐ (s').LiftedExterior :=
  (V[h]).prodCongr L[h]

private theorem warmTransportCrossedOrbitExteriorEndpoints (h : (s).closure = (s').closure)
    (z : (s).ExposedArray) (j : (s).Exterior) :
    (s').exteriorEndpoints (V[h] z) (eL[h] j) = (s).exteriorEndpoints z j := by
  have hStart : eV[h] (exteriorStart s j) = exteriorStart (s') (eL[h] j) := Subtype.ext (by
    change (originalWholePeriodEdge (s).closure j.val).1 = (originalWholePeriodEdge (s').closure j.val).1
    rw [h])
  have hEnd : eV[h] (exteriorEnd s j) = exteriorEnd (s') (eL[h] j) := Subtype.ext (by
    change (originalWholePeriodEdge (s).closure j.val).2 = (originalWholePeriodEdge (s').closure j.val).2
    rw [h])
  change (fun _ ↦ V[h] z (exteriorStart (s') (eL[h] j)), fun _ ↦ V[h] z (exteriorEnd (s') (eL[h] j))) = _
  rw [← hStart, ← hEnd]
  simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem warmTransportCrossedOrbitFreezePins (h : (s).closure = (s').closure)
    (z : (s).ExposedArray) (j : (s).Arm) :
    (s').freezePins j (V[h] z) = (s).freezePins j z := by
  have hVertex (i : ℕ) : armVertex (s') j i = armVertex s j i := by
    unfold armVertex
    rw [h]
    rfl
  have hStart : eV[h] (armStart s j) = armStart (s') j := Subtype.ext ((hVertex 0).symm)
  have hEnd : eV[h] (armEnd s j) = armEnd (s') j := Subtype.ext ((hVertex _).symm)
  have hEnds : (s').armEndpoints (V[h] z) j = (s).armEndpoints z j := by
    change (fun _ ↦ V[h] z (armStart (s') j), fun _ ↦ V[h] z (armEnd (s') j)) = _
    rw [← hStart, ← hEnd]
    simp only [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  unfold OpenArmWholePeriodStitch.freezePins
  rw [hEnds]

local notation "T₀[" h "]" => p.warmTransportCrossedOrbitLiftedEquiv a a' c c' h

theorem warmTransportCrossedOrbitLiftedFreezeArmKernel (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (j : (s).Active × Fin 2) :
    (s').liftedFreezeArmKernel j (T₀[h] z) = (s).liftedFreezeArmKernel j z := by
  simp only [OpenArmWholePeriodStitch.liftedFreezeArmKernel, OpenArmWholePeriodStitch.freezeArmKernel,
    Kernel.comap_apply]
  let e := (s).freezeArmIndex j
  change openArmTaggedLiftedPinnedKernel e b.side (s).armDuration.property ((s').freezePins e (V[h] z.1)) =
    openArmTaggedLiftedPinnedKernel e b.side (s).armDuration.property ((s).freezePins e z.1)
  exact congrArg (openArmTaggedLiftedPinnedKernel e b.side (s).armDuration.property)
    (p.warmTransportCrossedOrbitFreezePins a a' c c' h z.1 e)

set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 130000 in
theorem measurePreserving_warmTransportCrossedOrbitLiftedEquiv (h : (s).closure = (s').closure) :
    MeasurePreserving T₀[h] (s).liftedExteriorMeasure (s').liftedExteriorMeasure := by
  let K := (s).exteriorLiftKernel
  let K' := (s').exteriorLiftKernel
  have hV : MeasurePreserving V[h] (s).exposedVolume (s').exposedVolume :=
    measurePreserving_piCongrLeft (fun _ : (s').Exposed ↦ (volume : Measure (Torus b.side))) eV[h]
  have hL (z : (s).ExposedArray) : MeasurePreserving L[h] (K z) (K' (V[h] z)) := by
    let μ (j : (s').Exterior) := exteriorLiftOne (s') j (V[h] z)
    let _ (j : (s').Exterior) : SigmaFinite (μ j) := IsFiniteMeasure.toSigmaFinite _
    have hK : (fun j : (s).Exterior ↦ exteriorLiftOne s j z) = fun j ↦ μ (eL[h] j) := by
      funext j
      unfold μ
      rw [exteriorLiftOne_apply, exteriorLiftOne_apply]
      unfold exteriorHeat
      rw [p.warmTransportCrossedOrbitExteriorEndpoints a a' c c' h]
      rfl
    change MeasurePreserving L[h] (Measure.pi fun j ↦ exteriorLiftOne s j z) (Measure.pi μ)
    rw [hK]
    exact measurePreserving_piCongrLeft μ eL[h]
  refine ⟨(T₀[h]).measurable, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hF := hf.comp (T₀[h]).measurable
  rw [lintegral_map hf (T₀[h]).measurable]
  change (∫⁻ z, (f ∘ T₀[h]) z ∂(s).exposedVolume ⊗ₘ K) =
    ∫⁻ z, f z ∂(s').exposedVolume ⊗ₘ K'
  rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hf,
    ← hV.lintegral_comp (hf.lintegral_kernel_prod_right' (κ := K'))]
  exact lintegral_congr fun z ↦ (hL z).lintegral_comp (hf.comp measurable_prodMk_left)

/-- The frozen lifted arms stay at the same original physical leg slots. -/
def warmTransportCrossedOrbitFreezeEquiv (h : (s).closure = (s').closure) (F : Finset (p.stitch).Active) :
    (s).PhysicalFreezeBranchRecord F ≃ᵐ (s').PhysicalFreezeBranchRecord F :=
  (T₀[h]).prodCongr (MeasurableEquiv.refl _)

set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The actual lifted frozen prior is invariant within the fixed physical crossing. -/
theorem measurePreserving_warmTransportCrossedOrbitFreezeEquiv (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) :
    let i (j : FrozenArm F) : (s).Active × Fin 2 := j.val
    let i' (j : FrozenArm F) : (s').Active × Fin 2 := j.val
    let K := openArmProductKernel (fun j ↦ (s).liftedFreezeArmKernel (i j))
    let K' := openArmProductKernel (fun j ↦ (s').liftedFreezeArmKernel (i' j))
    MeasurePreserving (p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F)
      ((s).liftedExteriorMeasure ⊗ₘ K) ((s').liftedExteriorMeasure ⊗ₘ K') := by
  intro i i' K K'
  let _ : IsMarkovKernel K := by unfold K; infer_instance
  let _ : IsMarkovKernel K' := by unfold K'; infer_instance
  have hK : K.comap (T₀[h]).symm (T₀[h]).symm.measurable = K' := by
    ext z : 1
    rw [Kernel.comap_apply]
    change Measure.pi (fun j : FrozenArm F ↦ (s).liftedFreezeArmKernel j.val ((T₀[h]).symm z)) =
      Measure.pi (fun j : FrozenArm F ↦ (s').liftedFreezeArmKernel j.val z)
    apply congrArg Measure.pi
    funext j
    have hj := p.warmTransportCrossedOrbitLiftedFreezeArmKernel a a' c c' h ((T₀[h]).symm z) j.val
    rw [(T₀[h]).apply_symm_apply] at hj
    exact hj.symm
  refine ⟨(p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F).measurable, ?_⟩
  have hMap := map_compProd_baseEquiv (s).liftedExteriorMeasure (T₀[h]) K
  rw [(p.measurePreserving_warmTransportCrossedOrbitLiftedEquiv a a' c c' h).map_eq, hK] at hMap
  exact hMap

end
end BoseEinstein.WholePeriodCanonicalRawBranch
