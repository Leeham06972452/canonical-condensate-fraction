import BoseEinstein.ExchangeFillingManyChartPhysicalGroupedShift
import BoseEinstein.ExchangeFillingManyChartDerivativeSymmetry

/-! The actual occupation derivatives are the ordinary derivatives of the physical output waves. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped BigOperators Classical ENNReal
noncomputable section

open private exchangeFibresFin exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

variable {C : Type} {I : Type*} [Fintype C] [Fintype I] [DecidableEq I] [MeasurableSpace C]
variable {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "nativeWave" => Lp ℂ 2 nativeVolume
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))
local notation "Tagged" => (Σ s : S, outputTorus L M s)

omit [DecidableEq I] in
theorem physicalGroupedNativeEmbedding_quasiMeasurePreserving (k : Occ) :
    Measure.QuasiMeasurePreserving (physicalGroupedNativeEmbedding (L := L) (M := M) k)
      (exchangeSectorMeasure η k.val) nativeVolume := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let f (z : I → Tagged) := fun j ↦ outputPointOfSpecies L M (z j)
  have hf : MeasurePreserving f (Measure.pi (fun _ : I ↦ exchangeSpeciesSumMeasure μ)) nativeVolume :=
    measurePreserving_outputPointOfSpecies_pi
  exact hf.quasiMeasurePreserving.comp ((exchangeAssignment_quasiMeasurePreserving μ a).comp
    ((measurePreserving_exchangeJoinSector μ a k ha).quasiMeasurePreserving.comp
      ((measurePreserving_physicalOutputSectorEquiv k.val).symm (physicalOutputSectorEquiv k.val)).quasiMeasurePreserving))

/-- Project an actual labelled output to its normalized physical occupation wave. -/
def physicalGroupedOutputWave (k : Occ) : nativeWave →L[ℂ] ExchangeSectorL2 η k.val :=
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) •
    ((physicalOutputSectorWave k.val).toContinuousLinearMap.comp ((exchangeGroupSector μ a k ha).toContinuousLinearMap.comp
      ((lp.evalCLM ℂ (fun a : I → S ↦ ExchangeAssignmentL2 μ a) 2 a).comp
        ((exchangeFillingAssignmentIsometry μ).toContinuousLinearMap.comp outputTagging.toContinuousLinearMap))))

/-- The actual normalized physical occupation wave representative. -/
def physicalGroupedOutputValue (k : Occ) (V : (I → Point) → ℂ) (x : ExchangeSectorPositions Tori k.val) : ℂ :=
  (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) * V (physicalGroupedNativeEmbedding k x)

set_option maxHeartbeats 1250000 in
theorem physicalGroupedOutputWave_ae (k : Occ) (u : nativeWave) (V : (I → Point) → ℂ)
    (hV : u =ᵐ[nativeVolume] V) :
    physicalGroupedOutputWave k u =ᵐ[exchangeSectorMeasure η k.val] physicalGroupedOutputValue k V := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let f (z : I → Tagged) := fun j ↦ outputPointOfSpecies L M (z j)
  have hf : MeasurePreserving f (Measure.pi (fun _ : I ↦ exchangeSpeciesSumMeasure μ)) nativeVolume :=
    measurePreserving_outputPointOfSpecies_pi
  let b := exchangeFillingAssignmentIsometry μ (outputTagging u) a
  let g := exchangeGroupSector μ a k ha b
  let p := measurePreserving_exchangeJoinSector μ a k ha
  let e := (measurePreserving_physicalOutputSectorEquiv (L := L) (M := M) k.val).symm (physicalOutputSectorEquiv k.val)
  let r := (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ)
  have hTagged : outputTagging u =ᵐ[Measure.pi (fun _ : I ↦ exchangeSpeciesSumMeasure μ)] fun z ↦ V (f z) :=
    (Lp.coeFn_compMeasurePreserving u hf).trans (hf.quasiMeasurePreserving.ae hV)
  have hBranch := (exchangeFillingAssignmentIsometry_ae μ (outputTagging u) a).trans
    ((exchangeAssignment_quasiMeasurePreserving μ a).ae hTagged)
  have hGroup := (Lp.coeFn_compMeasurePreserving b p).trans (p.quasiMeasurePreserving.ae hBranch)
  have hPhys := (Lp.coeFn_compMeasurePreserving g e).trans (e.quasiMeasurePreserving.ae hGroup)
  change r • physicalOutputSectorWave k.val g =ᵐ[exchangeSectorMeasure η k.val] physicalGroupedOutputValue k V
  filter_upwards [Lp.coeFn_smul r (physicalOutputSectorWave k.val g), hPhys] with x hx hy
  change physicalOutputSectorWave k.val g x = V (physicalGroupedNativeEmbedding k x) at hy
  exact hx.trans (congrArg (r * ·) hy)

set_option maxHeartbeats 950000 in
/-- A native Cartesian derivative, normalized and projected through the true
occupation channel, is the derivative of the ordinary physical occupation wave. -/
theorem physicalGroupedOutputWave_ae_derivative (k : Occ) (q : Σ s, Fin (k.val s)) (j : Fin 3)
    (V : (I → Point) → ℂ) (u : nativeWave)
    (hV : u =ᵐ[nativeVolume] directionalDerivative (physicalGroupedNativeLabel k q) j V) :
    physicalGroupedOutputWave k u =ᵐ[exchangeSectorMeasure η k.val]
      fun x ↦ deriv (fun t ↦ physicalGroupedOutputValue k V (physicalGroupedShift k.val q j t x)) 0 := by
  filter_upwards [physicalGroupedOutputWave_ae k u _ hV] with x hx
  rw [hx]
  simp only [physicalGroupedOutputValue, physicalGroupedNativeEmbedding_shift, deriv_const_mul_field]
  rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
