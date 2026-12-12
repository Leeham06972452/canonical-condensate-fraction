import BoseEinstein.ExchangeFillingNativeReblockedKinetic
import BoseEinstein.ExchangeFillingOccupationArmSplit

/-! Native kinetic energies in the actual selected-arm and spectator coordinates. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private exchangeFibresFin exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private exchangeFillingGroupedShift from BoseEinstein.ExchangeFillingNativeGroupedKinetic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "Tori" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "Occupations" => ExchangeOccupations (Option Bool) (Fintype.card ι)

private theorem exchangeSectorArmSplit_snd_apply (k : Option Bool → ℕ) (s : Option Bool)
    (x : ExchangeSectorPositions Tori k) (r : {r : Option Bool // r ≠ s}) :
    (exchangeSectorArmSplit k s x).2 r = x r.val := rfl

private theorem exchangeSectorArmSplit_groupedShift (k : Option Bool → ℕ) (s : Option Bool)
    (i : Fin (k s)) (j : Fin 3) (t : ℝ)
    (z : (Fin (k s) → Tori s) × ExchangeSectorSpectators (X := Tori) k s) :
    exchangeFillingGroupedShift L M k ⟨s, i⟩ j t ((exchangeSectorArmSplit k s).symm z) =
      (exchangeSectorArmSplit k s).symm
        (Function.update z.1 i (exchangeFillingOutputSpeciesShift L M j t s (z.1 i)), z.2) := by
  let e := exchangeSectorArmSplit (X := Tori) k s
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · rw [exchangeSectorArmSplit_fst]
    simp only [exchangeFillingGroupedShift, Function.update_self, exchangeSectorArmSplit_symm_selected]
  · funext r
    rw [exchangeSectorArmSplit_snd_apply]
    simp only [exchangeFillingGroupedShift, Function.update_of_ne r.property]
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply z)) r

/-- The pointwise selected-arm slice of the true occupation representative.
The multiplicity factor is exactly the one used for the actual reblocked wave. -/
def exchangeFillingNativeReblockedArmValue (V : (ι → Point) → ℂ) (k : Occupations) (s : Option Bool)
    (z : (Fin (k.val s) → Tori s) × ExchangeSectorSpectators (X := Tori) k.val s) : ℂ :=
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) *
    V (exchangeFillingNativeAssignmentEmbed L M a
      (exchangeJoinSector a k ha ((exchangeSectorArmSplit k.val s).symm z)))

set_option maxHeartbeats 1100000 in
/-- The actual normalized occupation derivative, in the true arm and
spectator coordinates, is the derivative of the corresponding slice. -/
theorem exchangeFillingNativeReblockedArmDerivative_ae
    (o : Torus L) (p : Torus M) {V : (ι → Point) → ℂ} (hV : ExchangeFillingChartSmooth o p p V)
    (k : Occupations) (s : Option Bool) (i : Fin (k.val s)) (j : Fin 3) :
    let D := fun q : ι × Fin 3 ↦ (memLp_exchangeFillingDirectionalDerivative o p hV q.1 q.2).toLp
      (exchangeFillingDirectionalDerivative q.1 q.2 V)
    let ν := (Measure.pi fun _ : Fin (k.val s) ↦ SpeciesVolume s).prod
      (exchangeSectorSpectatorMeasure SpeciesVolume k.val s)
    exchangeSectorArmWave SpeciesVolume k.val s
        (exchangeFillingNativeReblockedDerivative L M D k (⟨s, i⟩, j)) =ᵐ[ν]
      fun z ↦ deriv (fun t ↦ exchangeFillingNativeReblockedArmValue L M V k s
        (Function.update z.1 i (exchangeFillingOutputSpeciesShift L M j t s (z.1 i)), z.2)) 0 := by
  intro D ν
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let U := exchangeFillingNativeGroupAssignment L M a k ha (D (exchangeFibresFin a k ha ⟨s, i⟩, j))
  let E := exchangeSectorArmWave SpeciesVolume k.val s
  let T := (measurePreserving_exchangeSectorArmSplit SpeciesVolume k.val s).symm
    (exchangeSectorArmSplit k.val s)
  let r := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
  have hDer := exchangeFillingNativeGroupAssignment_ae_deriv L M o p hV a k ha ⟨s, i⟩ j
  change E (r • U) =ᵐ[ν] _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  filter_upwards [Lp.coeFn_smul (r : ℂ) (E U), exchangeSectorArmWave_ae SpeciesVolume k.val s U,
    T.quasiMeasurePreserving.ae hDer] with z hS hE hU
  change U ((exchangeSectorArmSplit k.val s).symm z) = _ at hU
  calc
    _ = (r : ℂ) * (E U) z := hS
    _ = (r : ℂ) * U ((exchangeSectorArmSplit k.val s).symm z) := congrArg ((r : ℂ) * ·) hE
    _ = _ := by
      rw [hU]
      simp only [exchangeFillingNativeReblockedArmValue, r]
      simp_rw [← exchangeSectorArmSplit_groupedShift L M k.val s i j _ z]
      rw [deriv_const_mul_field]

end
end BoseEinstein
