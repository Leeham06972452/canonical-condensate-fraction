import BoseEinstein.ExchangeFillingManyChartPhysicalKineticReblock
import BoseEinstein.ExchangeFillingNativeArmSliceKinetic

/-! The measured spectator slice has the true periodic Cartesian derivatives. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped BigOperators Classical ENNReal
noncomputable section

open private hasDerivAt_update_configurationCoordinate from BoseEinstein.ExchangeFillingNativeProductDerivative

variable {C : Type} {I : Type*} [Fintype C] [Fintype I] [DecidableEq I] [MeasurableSpace C]
variable {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "nativeWave" => Lp ℂ 2 nativeVolume

/-- The true occupation-arm wave in its physical and spectator coordinates. -/
def physicalGroupedArmWave (k : Occ) (s : S) : nativeWave →L[ℂ] Lp ℂ 2
    ((volume : Measure (Configuration ⟨k.val s, outputSpeciesSide L M s⟩)).prod (exchangeSectorSpectatorMeasure η k.val s)) :=
  (exchangeSectorArmWave η k.val s).toContinuousLinearMap.comp (physicalGroupedOutputWave k)

/-- The pointwise representative of the exact Cartesian occupation arm. -/
def physicalGroupedArmValue (k : Occ) (s : S) (V : (I → Point) → ℂ)
    (z : Configuration ⟨k.val s, outputSpeciesSide L M s⟩ × ExchangeSectorSpectators (X := Tori) k.val s) : ℂ :=
  physicalGroupedOutputValue k V ((exchangeSectorArmSplit k.val s).symm z)

omit [Fintype C] [MeasurableSpace C] in
private theorem exchangeSectorArmSplit_snd_exact (k : S → ℕ) (s : S)
    (x : ExchangeSectorPositions Tori k) (r : {r : S // r ≠ s}) : (exchangeSectorArmSplit k s x).2 r = x r.val := rfl

omit [Fintype C] [MeasurableSpace C] in
private theorem physicalGroupedShift_split (k : S → ℕ) (s : S) (i : Fin (k s)) (j : Fin 3) (t : ℝ)
    (z : Configuration ⟨k s, outputSpeciesSide L M s⟩ × ExchangeSectorSpectators (X := Tori) k s) :
    physicalGroupedShift k ⟨s, i⟩ j t ((exchangeSectorArmSplit k s).symm z) =
      (exchangeSectorArmSplit k s).symm (Function.update z.1 i
        (z.1 i + exchangeTorusShift (outputSpeciesSide L M s) j t), z.2) := by
  let e := exchangeSectorArmSplit (X := Tori) k s
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · rw [exchangeSectorArmSplit_fst]
    simp only [physicalGroupedShift, Function.update_self, exchangeSectorArmSplit_symm_selected]
  · funext r
    rw [exchangeSectorArmSplit_snd_exact]
    simp only [physicalGroupedShift, Function.update_of_ne r.property]
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply z)) r

set_option maxHeartbeats 1000000 in
theorem physicalGroupedArmWave_ae (k : Occ) (s : S) (u : nativeWave) (V : (I → Point) → ℂ)
    (hV : u =ᵐ[nativeVolume] V) :
    physicalGroupedArmWave k s u =ᵐ[
      (volume : Measure (Configuration ⟨k.val s, outputSpeciesSide L M s⟩)).prod (exchangeSectorSpectatorMeasure η k.val s)]
      physicalGroupedArmValue k s V := by
  let T := (measurePreserving_exchangeSectorArmSplit η k.val s).symm (exchangeSectorArmSplit k.val s)
  exact (exchangeSectorArmWave_ae η k.val s (physicalGroupedOutputWave k u)).trans
    (T.quasiMeasurePreserving.ae (physicalGroupedOutputWave_ae k u V hV))

set_option maxHeartbeats 1150000 in
/-- For any actual smooth slice, its Cartesian derivative is the projected
label derivative of the same native output wave. -/
theorem physicalGroupedArmWave_ae_coordinateDerivative (k : Occ) (s : S) (V : (I → Point) → ℂ)
    {v : Interaction} (g : ExchangeSectorSpectators (X := Tori) k.val s →
      SmoothTest ⟨k.val s, outputSpeciesSide L M s⟩ v)
    (hG : ∀ x y, (g y).toFun x = physicalGroupedArmValue k s V (x, y))
    (e : I × Fin 3 → nativeWave)
    (hE : ∀ q : I × Fin 3, e q =ᵐ[nativeVolume] directionalDerivative q.1 q.2 V)
    (q : Direction ⟨k.val s, outputSpeciesSide L M s⟩) :
    physicalGroupedArmWave k s (e (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2)) =ᵐ[
      (volume : Measure (Configuration ⟨k.val s, outputSpeciesSide L M s⟩)).prod (exchangeSectorSpectatorMeasure η k.val s)]
      fun z ↦ coordinateDerivative ⟨k.val s, outputSpeciesSide L M s⟩ (g z.2).toFun q z.1 := by
  let b : Box := ⟨k.val s, outputSpeciesSide L M s⟩
  let a := physicalGroupedNativeLabel k ⟨s, q.1⟩
  let E := exchangeSectorArmSplit (X := Tori) k.val s
  let T := (measurePreserving_exchangeSectorArmSplit η k.val s).symm E
  have hGd := physicalGroupedOutputWave_ae_derivative k ⟨s, q.1⟩ q.2 V (e (a, q.2)) (hE (a, q.2))
  filter_upwards [exchangeSectorArmWave_ae η k.val s (physicalGroupedOutputWave k (e (a, q.2))),
    T.quasiMeasurePreserving.ae hGd] with z hz hd
  change physicalGroupedArmWave k s (e (a, q.2)) z = coordinateDerivative b (g z.2).toFun q z.1
  refine hz.trans (hd.trans ?_)
  change deriv (fun t ↦ physicalGroupedOutputValue k V
    (physicalGroupedShift k.val ⟨s, q.1⟩ q.2 t ((exchangeSectorArmSplit k.val s).symm z))) 0 = _
  simp_rw [physicalGroupedShift_split]
  change deriv (fun t ↦ physicalGroupedArmValue k s V
      (Function.update z.1 q.1 (z.1 q.1 + exchangeTorusShift b.side q.2 t), z.2)) 0 = _
  simp_rw [← hG]
  exact (hasDerivAt_update_configurationCoordinate b (g z.2) z.1 q.1 q.2).deriv

/-- Integrating the smooth physical slice kinetic form gives exactly the
selected Cartesian share of the true output derivative energy. -/
theorem physicalGroupedArmSmoothSlice_kinetic (k : Occ) (s : S) (V : (I → Point) → ℂ)
    {v : Interaction} (g : ExchangeSectorSpectators (X := Tori) k.val s →
      SmoothTest ⟨k.val s, outputSpeciesSide L M s⟩ v)
    (hG : ∀ x y, (g y).toFun x = physicalGroupedArmValue k s V (x, y))
    (e : I × Fin 3 → nativeWave)
    (hE : ∀ q : I × Fin 3, e q =ᵐ[nativeVolume] directionalDerivative q.1 q.2 V) :
    let b : Box := ⟨k.val s, outputSpeciesSide L M s⟩
    let ν := exchangeSectorSpectatorMeasure η k.val s
    Integrable (fun y ↦ ∑ q : Direction b, ‖(g y).jet.2 q‖ ^ 2) ν ∧
    (∫ y, ∑ q : Direction b, ‖(g y).jet.2 q‖ ^ 2 ∂ν) =
      ∑ q : Direction b, ‖physicalGroupedArmWave k s (e (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2))‖ ^ 2 :=
  exchangeFillingSmoothSliceKinetic_integral _ g _ (physicalGroupedArmWave_ae_coordinateDerivative k s V g hG e hE)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
