import BoseEinstein.ExchangeFillingManyChartPhysicalOutput

/-! The native label shifts are the ordinary Cartesian shifts in each physical occupation arm. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open private exchangeFibresFin exchangeFibresFin_species exchangeJoinSector_apply_equiv
  exchangeOccupationRepresentative exchangeOccupationRepresentative_spec from BoseEinstein.ExchangeFillingFockReblockingWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

variable {C : Type} {I : Type*} [Fintype C] [Fintype I] [DecidableEq I] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)

/-- Read a true regrouped physical position in the native labelled torus union. -/
def physicalGroupedNativeEmbedding (k : Occ) (x : ExchangeSectorPositions Tori k.val) : I → Point :=
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  fun j ↦ outputPointOfSpecies L M (exchangeAssignmentInjection a
    (exchangeJoinSector a k ha ((physicalOutputSectorEquiv k.val).symm x)) j)

/-- The native label corresponding to an original chart, species and slot. -/
def physicalGroupedNativeLabel (k : Occ) : (Σ s, Fin (k.val s)) ≃ I :=
  exchangeFibresFin (exchangeOccupationRepresentative k) k (exchangeOccupationRepresentative_spec k)

/-- A grouped periodic Cartesian shift in its specified physical arm. -/
def physicalGroupedShift (k : S → ℕ) (q : Σ s, Fin (k s)) (j : Fin 3) (t : ℝ)
    (x : ExchangeSectorPositions Tori k) : ExchangeSectorPositions Tori k :=
  Function.update x q.1 (Function.update (x q.1) q.2
    (x q.1 q.2 + exchangeTorusShift (outputSpeciesSide L M q.1) j t))

omit [DecidableEq I] in
theorem physicalGroupedNativeEmbedding_apply_label (k : Occ) (x : ExchangeSectorPositions Tori k.val)
    (q : Σ s, Fin (k.val s)) :
    physicalGroupedNativeEmbedding k x (physicalGroupedNativeLabel k q) =
      outputPointOfSpecies L M ⟨q.1, (outputSpeciesTorusEquiv q.1).symm (x q.1 q.2)⟩ := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let e := exchangeFibresFin a k ha
  let z := (physicalOutputSectorEquiv (C := C) (L := L) (M := M) k.val).symm x
  change outputPointOfSpecies L M ⟨a (e q), exchangeJoinSector a k ha z (e q)⟩ = _
  rw [exchangeJoinSector_apply_equiv]
  apply congrArg (outputPointOfSpecies L M)
  have h : a (e q) = q.1 := exchangeFibresFin_species a k ha q
  apply Sigma.ext h
  change HEq (h.symm ▸ z q.1 q.2) (z q.1 q.2)
  rw [eqRec_eq_cast]
  exact cast_heq _ _

omit [Fintype C] in
private theorem outputSpeciesTorusEquiv_symm_shift (s : S) (j : Fin 3) (t : ℝ)
    (y : Torus (outputSpeciesSide L M s)) :
    outputPointOfSpecies L M ⟨s, (outputSpeciesTorusEquiv s).symm (y + exchangeTorusShift (outputSpeciesSide L M s) j t)⟩ =
      shiftPoint j t (outputPointOfSpecies L M ⟨s, (outputSpeciesTorusEquiv s).symm y⟩) := by
  cases s with
  | none => rfl
  | some s => rcases s with ⟨c, b⟩; rfl

set_option maxHeartbeats 1050000 in
/-- The actual grouping intertwines the native shift and the ordinary periodic shift. -/
theorem physicalGroupedNativeEmbedding_shift (k : Occ) (q : Σ s, Fin (k.val s))
    (j : Fin 3) (t : ℝ) (x : ExchangeSectorPositions Tori k.val) :
    physicalGroupedNativeEmbedding k (physicalGroupedShift k.val q j t x) =
      Function.update (physicalGroupedNativeEmbedding k x) (physicalGroupedNativeLabel k q)
        (shiftPoint j t (physicalGroupedNativeEmbedding k x (physicalGroupedNativeLabel k q))) := by
  let e := physicalGroupedNativeLabel k
  funext a
  obtain ⟨r, rfl⟩ := e.surjective a
  by_cases h : r = q
  · subst r
    rw [Function.update_self, physicalGroupedNativeEmbedding_apply_label, physicalGroupedNativeEmbedding_apply_label]
    simp only [physicalGroupedShift, Function.update_self]
    exact outputSpeciesTorusEquiv_symm_shift q.1 j t (x q.1 q.2)
  · rw [Function.update_of_ne (e.injective.ne h), physicalGroupedNativeEmbedding_apply_label,
      physicalGroupedNativeEmbedding_apply_label]
    congr 2
    rcases q with ⟨s, i⟩
    rcases r with ⟨r, l⟩
    by_cases hr : r = s
    · subst r
      have hl : l ≠ i := fun he ↦ h (he ▸ rfl)
      simp only [physicalGroupedShift, Function.update_self, Function.update_of_ne hl]
    · simp only [physicalGroupedShift, Function.update_of_ne hr]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
