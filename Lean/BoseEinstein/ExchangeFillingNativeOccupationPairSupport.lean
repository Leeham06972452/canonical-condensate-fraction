import BoseEinstein.ExchangeFillingNativePlateauHardCore
import BoseEinstein.PositionWeightedMass

/-! Pair exclusion in every retained auxiliary occupation component. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private exchangeNativePlateauPairOutputTest_measurable exchangePlateauPairIndicator_bounds
  from BoseEinstein.ExchangeFillingNativePlateauPairLaw
open private exchangeNativePlateauPairOutputTest_eq_one_iff
  from BoseEinstein.ExchangeFillingNativePlateauHardCore

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {L M : SideLength} (p : Torus M)

local notation "Z" => Fin 3 → ℝ
local notation "Species" => exchangeFillingOutputTorus L M
local notation "ν" => exchangeFillingOutputSpeciesVolume L M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

local instance NativeOccupationPairSupportOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem exchangeFillingOccupationAuxiliaryPlateauPair_test_measurable
    (P : Set Z) (hP : MeasurableSet P) (B : Z → Z → Prop)
    (hB : MeasurableSet {z : Z × Z | B z.1 z.2})
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) :
    Measurable (exchangeFillingOccupationAuxiliaryPlateauTest (L := L) p
      (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) k) := by
  let : DecidableEq Z := Classical.decEq Z
  let f := localExchangeLift M p
  let A := f ⁻¹' P
  have hf : Measurable f := (measurePreserving_localExchangeLift M p).measurable
  let G (x : Fin (k.val (some true)) → Torus M) : ℝ :=
    if exchangePlateauPairPresent B (fun z ↦
      ∑ i, if (if x i ∈ A then some (f (x i)) else none) = some z then 1 else 0) then 1 else 0
  have hG := measurable_exchangePlateauPairPresent (ι := Fin (k.val (some true))) f hf (hf hP) hB
  have hProj : Measurable (fun x : ExchangeSectorPositions Species k.val ↦ x (some true)) := measurable_pi_apply _
  have hEq : exchangeFillingOccupationAuxiliaryPlateauTest (L := L) p
      (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) k =
      G ∘ (fun x : ExchangeSectorPositions Species k.val ↦ x (some true)) := by
    funext x
    let y : Fin (k.val (some true)) → Torus M := x (some true)
    change exchangePlateauPairIndicator B (fun z ↦
        ∑ i, if f (y i) ∈ exchangePlateauSingleton P z then 1 else 0) =
      exchangePlateauPairIndicator B (fun z ↦
        ∑ i, if (if y i ∈ A then some (f (y i)) else none) = some z then 1 else 0)
    apply congrArg (exchangePlateauPairIndicator B)
    funext z
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : f (y i) ∈ P
    · simp [exchangePlateauSingleton, A, hx]
    · simp [exchangePlateauSingleton, A, hx]
  exact hEq.symm ▸ hG.comp hProj

variable [DecidableEq ι]

set_option maxHeartbeats 2400000 in
/-- The native tagging and occupation reblock preserve exclusion of a measurable
plateau pair event in every individual occupation sector. -/
theorem exchangeFillingNative_reblock_ae_auxiliaryPlateauPairSupport
    (P : Set Z) (hP : MeasurableSet P) (B : Z → Z → Prop)
    (hB : MeasurableSet {z : Z × Z | B z.1 z.2}) (V : Lp ℂ 2 OutputVolume)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂OutputVolume, V (x ∘ σ) = V x)
    (hSupport : ∀ᵐ x ∂OutputVolume, V x = 0 ∨
      exchangeNativePlateauOutputTest p (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 0) :
    let W := exchangeFillingNativeTagging L M V
    let hW := exchangeFillingNativeTagging_preserves_symmetry L M V hSym
    let A := exchangeFillingAssignmentIsometry ν W
    let hA := exchangeFillingAssignmentIsometry_mem_bosonic ν W hW
    let R := exchangeBosonicReblock ν ⟨A, hA⟩
    ∀ k : ExchangeOccupations (Option Bool) (Fintype.card ι),
      ∀ᵐ x ∂exchangeSectorMeasure ν k.val, (R k).val x = 0 ∨
        exchangeFillingOccupationAuxiliaryPlateauTest (L := L) p
          (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) k x = 0 := by
  intro W hW A hA R
  let Q := exchangePlateauSingleton P
  let t := exchangePlateauPairIndicator B
  let g (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) :=
    exchangeFillingOccupationAuxiliaryPlateauTest (L := L) p Q t k
  have hOut := exchangeNativePlateauPairOutputTest_measurable (ι := ι) (L := L) p P hP B hB
  have hOut₀ (x : ι → ExchangeFillingChartPoint L M M) : 0 ≤ exchangeNativePlateauOutputTest p Q t x :=
    (exchangePlateauPairIndicator_bounds B _).1
  have hOut₁ (x : ι → ExchangeFillingChartPoint L M M) : exchangeNativePlateauOutputTest p Q t x ≤ 1 :=
    (exchangePlateauPairIndicator_bounds B _).2
  have hTrace := exchangeFillingNative_reblock_auxiliaryPlateauTest_expectation p Q t V hSym hOut hOut₀ hOut₁
  have hZero : (∑ k : ExchangeOccupations (Option Bool) (Fintype.card ι),
        ∫ x, g k x * ‖(R k).val x‖ ^ 2 ∂exchangeSectorMeasure ν k.val) = 0 := by
    refine hTrace.trans ?_
    calc
      _ = ∫ _ : ι → ExchangeFillingChartPoint L M M, (0 : ℝ) ∂OutputVolume := by
        apply integral_congr_ae
        filter_upwards [hSupport] with x hx
        rcases hx with hx | hx
        · simp only [hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        · change exchangeNativePlateauOutputTest p Q t x = 0 at hx
          rw [hx, zero_mul]
      _ = _ := integral_zero _ _
  have hPos (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (x : ExchangeSectorPositions Species k.val) :
      0 ≤ g k x * ‖(R k).val x‖ ^ 2 := mul_nonneg (exchangePlateauPairIndicator_bounds B _).1 (sq_nonneg _)
  intro k
  have hK : (∫ x, g k x * ‖(R k).val x‖ ^ 2 ∂exchangeSectorMeasure ν k.val) = 0 := by
    refine le_antisymm ?_ (integral_nonneg (hPos k))
    rw [← hZero]
    exact Finset.single_le_sum
      (f := fun k' ↦ ∫ x, g k' x * ‖(R k').val x‖ ^ 2 ∂exchangeSectorMeasure ν k'.val)
      (fun k' _ ↦ integral_nonneg (hPos k')) (Finset.mem_univ k)
  have hA : Integrable (fun x ↦ g k x * ‖(R k).val x‖ ^ 2) (exchangeSectorMeasure ν k.val) :=
    integrable_weighted_norm_sq (g k) (exchangeFillingOccupationAuxiliaryPlateauPair_test_measurable (L := L) p P hP B hB k)
      (fun _ ↦ (exchangePlateauPairIndicator_bounds B _).1)
      (fun _ ↦ (exchangePlateauPairIndicator_bounds B _).2) (R k).val
  have hAE := (integral_eq_zero_iff_of_nonneg (hPos k) hA).mp hK
  filter_upwards [hAE] with x hx
  change g k x * ‖(R k).val x‖ ^ 2 = 0 at hx
  rcases mul_eq_zero.mp hx with hx | hx
  · exact Or.inr hx
  · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

end
end BoseEinstein
