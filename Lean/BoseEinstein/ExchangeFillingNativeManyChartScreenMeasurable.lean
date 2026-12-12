import BoseEinstein.ExchangeFillingNativeManyChartUpperScreen

/-! Measurability of the simultaneous canonical upper screening angles. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {C ι : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "InputPoint" => Torus L ⊕ (C × Torus M)
local notation:max "upperZone" K:arg => (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))

private def auxiliaryTag (c : C) : InputPoint → Bool := Sum.elim (fun _ ↦ false) (fun z ↦ decide (z.1 = c))
private def physicalTagBool : InputPoint → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
private def auxiliaryPosition : InputPoint → Torus M := Sum.elim (fun _ ↦ 0) Prod.snd
private def physicalPosition : InputPoint → Torus L := Sum.elim id (fun _ ↦ 0)

omit [Fintype C] in
private theorem measurable_auxiliaryTag (c : C) : Measurable (auxiliaryTag (L := L) (M := M) c) := by
  apply measurable_const.sumElim
  have hC : MeasurableSet {z : C × Torus M | z.1 = c} := measurable_fst (measurableSet_singleton c)
  change Measurable (fun z : C × Torus M ↦ decide (z.1 = c))
  have h : Measurable (fun z : C × Torus M ↦ if z.1 = c then true else false) :=
    Measurable.ite hC measurable_const measurable_const
  convert h using 1
  funext z
  by_cases hz : z.1 = c <;> simp [hz]

omit [Fintype C] [MeasurableSingletonClass C] [DecidableEq C] in
private theorem measurable_physicalTagBool : Measurable (physicalTagBool (C := C) (L := L) (M := M)) :=
  measurable_const.sumElim measurable_const

omit [Fintype C] [MeasurableSingletonClass C] [DecidableEq C] in
private theorem measurable_auxiliaryPosition : Measurable (auxiliaryPosition (C := C) (L := L) (M := M)) :=
  measurable_const.sumElim measurable_snd

omit [Fintype C] [MeasurableSingletonClass C] [DecidableEq C] in
private theorem measurable_physicalPosition : Measurable (physicalPosition (C := C) (L := L) (M := M)) :=
  measurable_id.sumElim measurable_const

omit [Fintype C] in
private theorem measurable_upperPairScreen (K r : ℝ) (c : C) :
    Measurable (Function.uncurry (F.upperPairScreen K r c)) := by
  let o := F.physicalOrigin c
  let p := F.auxiliaryOrigin c
  let ζ := localExchangeAngle M p (upperZone K)
  have hζ : Measurable ζ := measurable_localExchangeAngle M p
    (contDiff_canonicalExchangeInsetCutoff _ _ _).continuous.measurable
  let A (z : Torus M × InputPoint) := ζ z.1 *
    (1 - torusVacancyCutoff L r 0 (localExchangeTransport M L p o z.1 - physicalPosition z.2))
  let B (z : Torus M × InputPoint) := ζ z.1 *
    (1 - torusVacancyCutoff M r 0 (z.1 - auxiliaryPosition z.2))
  have hTr := (measurable_localExchangeTransport M L p o).comp (measurable_fst : Measurable (Prod.fst : Torus M × InputPoint → Torus M))
  have hA : Measurable A := (hζ.comp measurable_fst).mul
    (measurable_const.sub ((continuous_torusVacancyCutoff L r 0).measurable.comp
      (hTr.sub (measurable_physicalPosition.comp measurable_snd))))
  have hB : Measurable B := (hζ.comp measurable_fst).mul
    (measurable_const.sub ((continuous_torusVacancyCutoff M r 0).measurable.comp
      (measurable_fst.sub (measurable_auxiliaryPosition.comp measurable_snd))))
  let G (z : Torus M × InputPoint) := if physicalTagBool z.2 then A z else if auxiliaryTag c z.2 then B z else 0
  have hG : Measurable G := Measurable.ite ((measurable_physicalTagBool.comp measurable_snd) (measurableSet_singleton true)) hA
    (Measurable.ite (((measurable_auxiliaryTag c).comp measurable_snd) (measurableSet_singleton true)) hB measurable_const)
  suffices hEq : G = Function.uncurry (F.upperPairScreen K r c) from hEq ▸ hG
  ext ⟨y, x⟩ : 1
  cases x with
  | inl x => simp [G, A, physicalTagBool, physicalPosition, Function.uncurry, upperPairScreen,
      exchangeFillingCrossTorusPairTest, exchangeTorusPairTest, o, p, ζ]
  | inr x =>
    obtain ⟨c', x⟩ := x
    by_cases h : c' = c <;> simp [G, B, h, physicalTagBool, auxiliaryTag, auxiliaryPosition, Function.uncurry,
      upperPairScreen, exchangeTorusPairTest, p, ζ]

variable [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
/-- Every actual simultaneous upper screen angle is measurable on the
native physical and independently tagged auxiliary position tori. -/
theorem measurable_upperScreenAngle (K r : ℝ) (a : ι) :
    Measurable (F.upperScreenAngle K r a : (ι → InputPoint) → ℝ) := by
  let f (c : C) (i : ι) (x : ι → InputPoint) := if i = a then 0 else
    F.upperPairScreen K r c (auxiliaryPosition (x a)) (x i)
  let V (c : C) (x : ι → InputPoint) := exchangeScreenAngle Finset.univ (fun i ↦ f c i x)
  have hf (c : C) (i : ι) : Measurable (f c i) := by
    by_cases hi : i = a
    · simp [f, hi]
    · unfold f
      simp only [hi, ite_false]
      have h : Measurable (fun x : ι → InputPoint ↦ (auxiliaryPosition (x a), x i)) :=
        (measurable_auxiliaryPosition.comp (measurable_pi_apply a)).prodMk (measurable_pi_apply i)
      exact (F.measurable_upperPairScreen K r c).comp h
  have hV (c : C) : Measurable (V c) := by
    unfold V exchangeScreenAngle
    exact measurable_const.mul (measurable_const.sub (Finset.measurable_prod _ (fun i _ ↦
      measurable_const.sub ((hf c i).pow_const 2))))
  let G (x : ι → InputPoint) := ∑ c, if auxiliaryTag c (x a) then V c x else 0
  have hG : Measurable G := Finset.measurable_sum _ fun c _ ↦ Measurable.ite
    (((measurable_auxiliaryTag c).comp (measurable_pi_apply a)) (measurableSet_singleton true))
    (hV c) measurable_const
  suffices h : F.upperScreenAngle K r a = G by rw [h]; exact hG
  funext x
  rcases h : x a with (_ | ⟨c, y⟩)
  · simp [upperScreenAngle, G, h, auxiliaryTag]
  · unfold G
    rw [Finset.sum_eq_single c]
    · simp [h, auxiliaryTag, upperScreenAngle, V, f, auxiliaryPosition]
    · intro k _ hkc
      simp [h, auxiliaryTag, Ne.symm hkc]
    · simp

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
