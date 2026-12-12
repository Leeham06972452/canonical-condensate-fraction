import BoseEinstein.ExchangeFillingNativeManyChartOccupations

/-! Native simultaneous wave support passes to each actual normalized species block. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeOccupationRepresentative exchangeOccupationRepresentative_spec exchangeReblockComponent
  exchangeJoinSector_apply_equiv exchangeFibresFin exchangeFibresFin_species
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "Label" => Fin (m + 1)
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "S" => Option (C × Bool)
local notation "Tagged" => (Σ s, outputTorus L M (C := C) s)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "K" => ExchangeOccupations S (Fintype.card Label)

local instance manyChartOccupationSupportFiberFintype (k : K) : Fintype (ExchangeOccupationFiber k) := Fintype.ofFinite _

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The original labelled native positions of the chosen occupation representative. -/
def occupationNativePositions (k : K) (x : ExchangeSectorPositions (outputTorus L M) k.val) : Label → Point :=
  let a := exchangeOccupationRepresentative k
  let h := exchangeOccupationRepresentative_spec k
  fun i ↦ outputPointOfSpecies L M (exchangeAssignmentInjection a (exchangeJoinSector a k h x) i)

omit [MeasurableSingletonClass C] in
/-- The normalized group representative uses only the appropriate species-assignment branch. -/
theorem quasiMeasurePreserving_occupationNativePositions (k : K) :
    Measure.QuasiMeasurePreserving (occupationNativePositions k) (exchangeSectorMeasure SpeciesVolume k.val) μ :=
  measurePreserving_outputPointOfSpecies_pi.quasiMeasurePreserving.comp
    ((exchangeAssignment_quasiMeasurePreserving SpeciesVolume (exchangeOccupationRepresentative k)).comp
      (measurePreserving_exchangeJoinSector SpeciesVolume _ k (exchangeOccupationRepresentative_spec k)).quasiMeasurePreserving)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The selected labels of a species recover exactly its grouped coordinates. -/
theorem occupationNativePositions_apply_species (k : K) (x : ExchangeSectorPositions (outputTorus L M) k.val) :
    ∃ e : (Σ s, Fin (k.val s)) ≃ Label, ∀ s i,
      occupationNativePositions k x (e ⟨s, i⟩) = outputPointOfSpecies L M (⟨s, x s i⟩ : Tagged) := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let e := exchangeFibresFin a k ha
  refine ⟨e, fun s i ↦ ?_⟩
  have hTag (s t : S) (h : s = t) (y : outputTorus L M s) : (⟨t, h ▸ y⟩ : Tagged) = ⟨s, y⟩ := by
    subst t
    rfl
  unfold occupationNativePositions exchangeAssignmentInjection
  rw [exchangeJoinSector_apply_equiv]
  exact congrArg (outputPointOfSpecies L M) (hTag _ _ (exchangeFibresFin_species a k ha ⟨s, i⟩).symm (x s i))

set_option maxHeartbeats 2000000 in
/-- Actual occupation-wave values are the true joint native representative
in canonical labelled coordinates, with its exact multinomial normalization. -/
theorem jointOccupations_ae_nativeValue
    (θ : Label → (Label → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm Label) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x) (k : K) :
    (F.jointOccupations θ hθ hPhysical hEqv u U hU hRep hSym k).val =ᵐ[exchangeSectorMeasure SpeciesVolume k.val]
      fun x ↦ (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) * F.jointValue θ U (occupationNativePositions k x) := by
  let v := F.jointIsometry θ hθ hPhysical u
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let w := outputTagging v
  let W := exchangeFillingAssignmentIsometry SpeciesVolume w
  let Z := exchangeGroupSector SpeciesVolume a k ha (W a)
  let r : ℂ := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
  have hRead : (F.jointOccupations θ hθ hPhysical hEqv u U hU hRep hSym k).val = r • Z := by
    unfold jointOccupations exchangeBosonicReblock
    change (exchangeReblockComponent SpeciesVolume _ k).val = _
    unfold exchangeReblockComponent
    simp only [Submodule.coe_smul_of_tower, RCLike.real_smul_eq_coe_smul («K» := ℂ)]
    change _ • Z = r • Z
    apply congrArg (fun t : ℂ ↦ t • Z)
    unfold r
    congr 3
  have hJoin := measurePreserving_exchangeJoinSector SpeciesVolume a k ha
  have hAssign := exchangeAssignment_quasiMeasurePreserving SpeciesVolume a
  have hTag : MeasurePreserving (fun z : Label → Tagged ↦ fun i ↦ outputPointOfSpecies L M (z i))
      (Measure.pi (fun _ ↦ exchangeSpeciesSumMeasure SpeciesVolume)) μ := measurePreserving_outputPointOfSpecies_pi
  have h1 := Lp.coeFn_compMeasurePreserving (W a) hJoin
  have h2 := hJoin.quasiMeasurePreserving.ae (exchangeFillingAssignmentIsometry_ae SpeciesVolume w a)
  have h3 := hJoin.quasiMeasurePreserving.ae (hAssign.ae (Lp.coeFn_compMeasurePreserving v hTag))
  have h4 := (quasiMeasurePreserving_occupationNativePositions k).ae (F.jointIsometry_ae θ hθ hPhysical u U hU hRep)
  rw [hRead]
  filter_upwards [Lp.coeFn_smul r Z, h1, h2, h3, h4] with x hR hJ hW hw hV
  change (r • Z) x = r * F.jointValue θ U (occupationNativePositions k x)
  rw [hR, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact hJ.trans (hW.trans (hw.trans hV))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
