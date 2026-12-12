import BoseEinstein.ExchangeFillingNativeManyChartUpperNumberDeviation
import BoseEinstein.ExchangeFillingNativeManyChartOccupationPosition

/-! The exact grouped occupation expectation of the actual physical number deviation. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "S" => Option (C × Bool)
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Label" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "Occ" => ExchangeOccupations S (Fintype.card Label)

local instance upperOccupationNumberFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem count_physicalOfAssignment (a : Label → S) (x : ExchangeAssignmentPositions (outputTorus L M) a) :
    localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ fun i ↦ outputPointOfSpecies L M (exchangeAssignmentInjection a x i)) =
      (exchangeOccupation a).val none := by
  have hTag (i : Label) : (if inputPhysicalTag (forgetRoute (outputPointOfSpecies L M (exchangeAssignmentInjection a x i)))
      then (0 : ℕ) else 1) = if a i = none then 1 else 0 := by
    change (if inputPhysicalTag (forgetRoute (outputPointOfSpecies L M ⟨a i, x i⟩)) then (0 : ℕ) else 1) = _
    have h (t : S) (y : outputTorus L M t) :
        (if inputPhysicalTag (forgetRoute (outputPointOfSpecies L M ⟨t, y⟩)) then (0 : ℕ) else 1) = if t = none then 1 else 0 := by
      cases t <;> rfl
    exact h (a i) (x i)
  unfold localExchangePhysicalCount exchangeOccupation exchangeSpeciesCount
  simp only [Function.comp_apply, hTag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
  exact (Fintype.card_subtype _).symm

set_option maxHeartbeats 1300000 in
/-- The expected absolute physical number deviation from the actual grouped
wave is its exact native labelled position integral. -/
theorem sum_upperOccupations_physicalNumberDeviation_eq (K r : ℝ) (j : ℕ) (hj : j ≤ m + 1)
    (u : Lp ℂ 2 ν) (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x) :
    let W := F.upperOccupations K r u U hU hRep hSym
    (∑ k : Occ, |(k.val none : ℝ) - j| * ‖W k‖ ^ 2) =
      ∫ z, |(localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z) : ℝ) - j| *
        ‖F.jointValue (F.upperScreenAngle K r) U z‖ ^ 2 ∂μ := by
  intro W
  let Q (z : Label → Point) : ℕ := localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z)
  let G (z : Label → Point) := |(Q z : ℝ) - j|
  let θ := F.upperScreenAngle K r (ι := Label)
  have hTag : Measurable (inputPhysicalTag : InputPoint → Bool) := Measurable.sumElim measurable_const measurable_const
  have hQ : Measurable Q := Finset.measurable_sum _ (fun a _ ↦
    (Measurable.of_discrete : Measurable (fun b : Bool ↦ if b then (0 : ℕ) else 1)).comp
      (hTag.comp (measurable_forgetRoute.comp (measurable_pi_apply a))))
  have hG : Measurable G := (((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp hQ).sub measurable_const).abs
  have hTop (z : Label → Point) : Q z ≤ m + 1 := by
    unfold Q localExchangePhysicalCount
    calc
      _ ≤ ∑ _ : Label, (1 : ℕ) := Finset.sum_le_sum (fun i _ ↦ by split <;> decide)
      _ = _ := by simp
  have hGB (z : Label → Point) : G z ≤ ((m + 1 : ℕ) : ℝ) := by
    have hJ : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj
    have hZ : (Q z : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hTop z)
    exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) (Q z), hJ],
      by linarith only [hZ, Nat.cast_nonneg (α := ℝ) j]⟩
  have hRel (σ : Equiv.Perm Label) (z : Label → Point) : G (z ∘ σ) = G z := by
    have he : Q (z ∘ σ) = Q z := Equiv.sum_comp σ (fun a ↦ if inputPhysicalTag (forgetRoute (z a)) then (0 : ℕ) else 1)
    exact congrArg (fun n : ℕ ↦ |(n : ℝ) - j|) he
  have hOut := F.integral_jointOccupations_positionTest θ (F.measurable_upperScreenAngle K r)
    (F.upperScreenAngle_physical_zero K r) (F.upperScreenAngle_relabel K r) u U hU hRep hSym G hG
    (fun _ ↦ abs_nonneg _) hGB hRel (fun k _ ↦ |(k.val none : ℝ) - j|)
    (fun a k ha x ↦ congrArg (fun n : ℕ ↦ |(n : ℝ) - j|)
      ((count_physicalOfAssignment a (exchangeJoinSector a k ha x)).trans (congrArg (fun z : Occ ↦ z.val none) ha)))
  refine (Finset.sum_congr rfl (fun k _ ↦ ?_)).trans hOut
  rw [integral_const_mul, integral_lp_norm_sq]
  rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
