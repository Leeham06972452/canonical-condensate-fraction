import BoseEinstein.ExchangeFillingNativeManyChartLowerPairGeometry
import BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable

/-! Measurability of native simultaneous lower pair tests and weights. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private auxiliaryTag physicalTagBool auxiliaryPosition physicalPosition measurable_auxiliaryTag
  measurable_physicalTagBool measurable_auxiliaryPosition measurable_physicalPosition
  from BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable
open private measurable_physicalPairWeight from BoseEinstein.ExchangeFillingNativeManyChartUpperPairs

variable {C ι : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_lowerPairScreen (H K r : ℝ) (c : C) :
    Measurable (Function.uncurry (F.lowerPairScreen H K r c)) := by
  let o := F.physicalOrigin c
  let p := F.auxiliaryOrigin c
  let ζ := localExchangeAngle M p (canonicalExchangeLowerScreen H K)
  have hζ : Measurable ζ := measurable_localExchangeAngle M p
    (contDiff_canonicalExchangeLowerScreen H K).continuous.measurable
  let A (z : Torus M × InputPoint) := ζ z.1 *
    (1 - torusVacancyCutoff L r 0 (localExchangeTransport M L p o z.1 - physicalPosition z.2))
  have hTr := (measurable_localExchangeTransport M L p o).comp (measurable_fst : Measurable (Prod.fst : Torus M × InputPoint → Torus M))
  have hA : Measurable A := (hζ.comp measurable_fst).mul
    (measurable_const.sub ((continuous_torusVacancyCutoff L r 0).measurable.comp
      (hTr.sub (measurable_physicalPosition.comp measurable_snd))))
  let G (z : Torus M × InputPoint) := if physicalTagBool z.2 then A z else 0
  have hG : Measurable G := Measurable.ite ((measurable_physicalTagBool.comp measurable_snd) (measurableSet_singleton true))
    hA measurable_const
  suffices hEq : G = Function.uncurry (F.lowerPairScreen H K r c) from hEq ▸ hG
  ext ⟨y, x⟩ : 1
  cases x with
  | inl x => simp [G, A, physicalTagBool, physicalPosition, Function.uncurry, lowerPairScreen,
      exchangeFillingCrossTorusPairTest, exchangeTorusPairTest, o, p, ζ]
  | inr x => rfl

set_option maxHeartbeats 1100000 in
/-- The actual simultaneous lower screening angles are measurable. -/
theorem measurable_lowerScreenAngle [Fintype ι] [DecidableEq ι] (H K r : ℝ) (a : ι) :
    Measurable (F.lowerScreenAngle H K r a : (ι → InputPoint) → ℝ) := by
  let f (c : C) (i : ι) (x : ι → InputPoint) := if i = a then 0 else
    F.lowerPairScreen H K r c (auxiliaryPosition (x a)) (x i)
  let V (c : C) (x : ι → InputPoint) := exchangeScreenAngle Finset.univ (fun i ↦ f c i x)
  have hf (c : C) (i : ι) : Measurable (f c i) := by
    by_cases hi : i = a
    · simp [f, hi]
    · unfold f
      simp only [hi, ite_false]
      have h : Measurable (fun x : ι → InputPoint ↦ (auxiliaryPosition (x a), x i)) :=
        (measurable_auxiliaryPosition.comp (measurable_pi_apply a)).prodMk (measurable_pi_apply i)
      exact (F.measurable_lowerPairScreen H K r c).comp h
  have hV (c : C) : Measurable (V c) := by
    unfold V exchangeScreenAngle
    exact measurable_const.mul (measurable_const.sub (Finset.measurable_prod _ (fun i _ ↦
      measurable_const.sub ((hf c i).pow_const 2))))
  let G (x : ι → InputPoint) := ∑ c, if auxiliaryTag c (x a) then V c x else 0
  have hG : Measurable G := Finset.measurable_sum _ fun c _ ↦ Measurable.ite
    (((measurable_auxiliaryTag c).comp (measurable_pi_apply a)) (measurableSet_singleton true))
    (hV c) measurable_const
  suffices h : F.lowerScreenAngle H K r a = G by rw [h]; exact hG
  funext x
  rcases h : x a with (_ | ⟨c, y⟩)
  · simp [lowerScreenAngle, G, h, auxiliaryTag]
  · unfold G
    rw [Finset.sum_eq_single c]
    · simp [h, auxiliaryTag, lowerScreenAngle, V, f, auxiliaryPosition]
    · intro k _ hkc
      simp [h, auxiliaryTag, Ne.symm hkc]
    · simp

private def retainedAuxiliaryTag (c : C) : Point → Bool := Sum.elim (fun _ ↦ false)
  (fun z ↦ decide (z.1 = c ∧ z.2.1 = false))

private def nativeAuxiliaryPosition : Point → Torus M := Sum.elim (fun _ ↦ 0) (fun z ↦ z.2.2)

omit [Fintype C] in
private theorem measurable_retainedAuxiliaryTag (c : C) : Measurable (retainedAuxiliaryTag (L := L) (M := M) c) := by
  apply measurable_const.sumElim
  have hC : MeasurableSet {z : C × Bool × Torus M | z.1 = c} := measurable_fst (measurableSet_singleton c)
  have hB : MeasurableSet {z : C × Bool × Torus M | z.2.1 = false} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton false)
  have h : Measurable (fun z : C × Bool × Torus M ↦ if z.1 = c ∧ z.2.1 = false then true else false) :=
    Measurable.ite (hC.inter hB) measurable_const measurable_const
  convert h using 1
  funext z
  by_cases hz : z.1 = c ∧ z.2.1 = false <;> simp [hz]

/-- The actual physical and live auxiliary pair cost is measurable. -/
theorem measurable_livePairWeight (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hwL : Measurable (Function.uncurry wL)) (hwM : Measurable (Function.uncurry wM)) :
    Measurable (Function.uncurry (livePairWeight (C := C) wL wM)) := by
  have hPos : Measurable (nativeAuxiliaryPosition (C := C) (L := L) (M := M)) :=
    measurable_const.sumElim (measurable_snd.comp measurable_snd)
  let G (z : Point × Point) := physicalPairWeight wL z.1 z.2 +
    ∑ c, if retainedAuxiliaryTag c z.1 && retainedAuxiliaryTag c z.2 then
      wM (nativeAuxiliaryPosition z.1) (nativeAuxiliaryPosition z.2) else 0
  have hG : Measurable G := (measurable_physicalPairWeight wL hwL).add
    (Finset.measurable_sum _ (fun c _ ↦ Measurable.ite (by
      simp only [Bool.and_eq_true]
      exact ((measurable_retainedAuxiliaryTag c).comp measurable_fst (measurableSet_singleton true)).inter
        ((measurable_retainedAuxiliaryTag c).comp measurable_snd (measurableSet_singleton true)))
      (hwM.comp ((hPos.comp measurable_fst).prodMk (hPos.comp measurable_snd))) measurable_const))
  suffices hEq : G = Function.uncurry (livePairWeight wL wM) from hEq ▸ hG
  ext ⟨x, y⟩ : 1
  rcases x with (x | ⟨i, (_ | _), x⟩) <;> rcases y with (y | ⟨j, (_ | _), y⟩) <;>
    try solve | simp [G, physicalPairWeight, retainedAuxiliaryTag, livePairWeight, Function.uncurry]
  · by_cases hij : i = j
    · subst j
      simp only [G, physicalPairWeight, zero_add, retainedAuxiliaryTag, Sum.elim_inr,
        Bool.and_self, nativeAuxiliaryPosition, Function.uncurry, livePairWeight]
      rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    · simp only [G, physicalPairWeight, zero_add, retainedAuxiliaryTag, Sum.elim_inr,
        nativeAuxiliaryPosition, Function.uncurry, livePairWeight, hij, ite_false]
      apply Finset.sum_eq_zero
      intro c _
      by_cases h : i = c
      · subst c
        simp [Ne.symm hij]
      · simp [h]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
