import BoseEinstein.ExchangeFillingNativeArmSliceKinetic

/-! The normalized smooth arm representative is the actual reblocked arm wave. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

open private exchangeOccupationRepresentative exchangeOccupationRepresentative_spec exchangeReblockComponent
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private measurePreserving_exchangeFillingNativeOfTagged_pi from BoseEinstein.ExchangeFillingNativeOccupationWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "nativeVolume" => Measure.pi fun _ : ι ↦ pointVolume
local notation "NativeWave" => Lp ℂ 2 nativeVolume
local notation "Occupations" => ExchangeOccupations (Option Bool) (Fintype.card ι)

/-- The occupation vector of an actual native wave with bosonic
permutation symmetry. -/
def exchangeFillingNativeBosonicReblock (u : NativeWave)
    (hu : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂nativeVolume, u (x ∘ σ) = u x) :
    ExchangeOccupationHilbertSum (I := ι) SpeciesVolume :=
  exchangeBosonicReblock SpeciesVolume
    ⟨exchangeFillingNativeAssignmentRestriction L M u,
      exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume _
        (exchangeFillingNativeTagging_preserves_symmetry L M u hu)⟩

/-- The normalized arm projection, before requiring any symmetry of the
vector. On symmetric waves it equals the actual bosonic occupation arm. -/
def exchangeFillingNativeReblockedArmCLM (k : Occupations) (s : Option Bool) :
    NativeWave →L[ℂ] Lp ℂ 2 ((Measure.pi fun _ : Fin (k.val s) ↦ SpeciesVolume s).prod
      (exchangeSectorSpectatorMeasure SpeciesVolume k.val s)) :=
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) •
    ((exchangeSectorArmWave SpeciesVolume k.val s).toContinuousLinearMap.comp
      (exchangeFillingNativeGroupAssignment L M a k ha))

theorem exchangeFillingNativeReblockedArmCLM_apply_bosonic (u : NativeWave)
    (hu : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂nativeVolume, u (x ∘ σ) = u x) (k : Occupations) (s : Option Bool) :
    exchangeFillingNativeReblockedArmCLM L M k s u =
      exchangeSectorArmWave SpeciesVolume k.val s (exchangeFillingNativeBosonicReblock L M u hu k).val := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let A := exchangeFillingNativeGroupAssignment L M a k ha u
  let r := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
  have hOcc : (exchangeFillingNativeBosonicReblock L M u hu k).val = r • A := by
    unfold exchangeFillingNativeBosonicReblock exchangeBosonicReblock
    change (exchangeReblockComponent SpeciesVolume _ k).val = _
    unfold exchangeReblockComponent
    simp only [Submodule.coe_smul_of_tower]
    change _ • A = r • A
    apply congrArg (fun t : ℝ ↦ t • A)
    unfold r
    congr 2
    exact congrArg (fun F : Fintype (ExchangeOccupationFiber k) ↦ @Fintype.card _ F)
      (Subsingleton.elim _ _)
  rw [hOcc, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rfl

set_option maxHeartbeats 1400000 in
/-- The actual Cartesian arm wave of the bosonic occupation output has
the pointwise normalized arm representative used for its slice derivatives. -/
theorem exchangeFillingNativeBosonicReblock_armWave_ae (u : NativeWave)
    (hu : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂nativeVolume, u (x ∘ σ) = u x) {V : (ι → Point) → ℂ}
    (hV : u =ᵐ[nativeVolume] V) (k : Occupations) (s : Option Bool) :
    exchangeSectorArmWave SpeciesVolume k.val s (exchangeFillingNativeBosonicReblock L M u hu k).val =ᵐ[
      (Measure.pi fun _ : Fin (k.val s) ↦ SpeciesVolume s).prod
        (exchangeSectorSpectatorMeasure SpeciesVolume k.val s)]
      exchangeFillingNativeReblockedArmValue L M V k s := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let A := exchangeFillingNativeGroupAssignment L M a k ha u
  let E := exchangeSectorArmWave SpeciesVolume k.val s
  let T := (measurePreserving_exchangeSectorArmSplit SpeciesVolume k.val s).symm (exchangeSectorArmSplit k.val s)
  let r := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
  have hRep : A =ᵐ[exchangeSectorMeasure SpeciesVolume k.val]
      fun x ↦ V (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha x)) := by
    let P := measurePreserving_exchangeJoinSector SpeciesVolume a k ha
    let Q := measurePreserving_exchangeFillingNativeOfTagged_pi (ι := ι) L M
    let R := exchangeAssignment_quasiMeasurePreserving SpeciesVolume a
    exact (exchangeFillingNativeGroupAssignment_ae L M a k ha u).trans
      (P.quasiMeasurePreserving.ae (R.ae (Q.quasiMeasurePreserving.ae hV)))
  rw [← exchangeFillingNativeReblockedArmCLM_apply_bosonic L M u hu k s]
  change (r : ℂ) • E A =ᵐ[(Measure.pi fun _ : Fin (k.val s) ↦ SpeciesVolume s).prod
    (exchangeSectorSpectatorMeasure SpeciesVolume k.val s)] exchangeFillingNativeReblockedArmValue L M V k s
  filter_upwards [Lp.coeFn_smul (r : ℂ) (E A), exchangeSectorArmWave_ae SpeciesVolume k.val s A,
    T.quasiMeasurePreserving.ae hRep] with z hScale hA hValue
  calc
    _ = (r : ℂ) * (E A) z := hScale
    _ = (r : ℂ) * A ((exchangeSectorArmSplit k.val s).symm z) := congrArg ((r : ℂ) * ·) hA
    _ = _ := congrArg ((r : ℂ) * ·) hValue

end
end BoseEinstein
