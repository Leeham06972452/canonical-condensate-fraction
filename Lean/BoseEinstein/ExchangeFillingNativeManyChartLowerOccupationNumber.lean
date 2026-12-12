import BoseEinstein.ExchangeFillingNativeManyChartLowerRealCount
import BoseEinstein.ExchangeFillingNativeManyChartLowerOccupations
import BoseEinstein.ExchangeFillingNativeManyChartOccupationPosition

/-! The lower auxiliary number test on the actual grouped output. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

open private measurable_lowerLiveAuxiliaryFeature from BoseEinstein.ExchangeFillingNativeManyChartLowerRealCount

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "S" => Option (C × Bool)
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Label" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "Occ" => ExchangeOccupations S (Fintype.card Label)

local instance lowerOccupationNumberFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem count_lowerLiveAuxiliaryOfAssignment (c : C) (a : Label → S)
    (x : ExchangeAssignmentPositions (outputTorus L M) a) :
    (∑ i, lowerLiveAuxiliaryFeature c (outputPointOfSpecies L M (exchangeAssignmentInjection a x i))) =
      (exchangeOccupation a).val (some (c, false)) := by
  have hFeature (t : S) (y : outputTorus L M t) :
      lowerLiveAuxiliaryFeature c (outputPointOfSpecies L M ⟨t, y⟩) = if t = some (c, false) then 1 else 0 := by
    rcases t with _ | ⟨e, b⟩
    · rfl
    · simp only [outputPointOfSpecies, auxiliaryPoint, lowerLiveAuxiliaryFeature, Option.some.injEq, Prod.mk.injEq]
  simp only [exchangeAssignmentInjection, hFeature, exchangeOccupation, exchangeSpeciesCount,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
  exact (Fintype.card_subtype _).symm

set_option maxHeartbeats 1100000 in
/-- The live auxiliary occupation mean is exactly its labelled lower output position test. -/
theorem sum_lowerOccupations_liveNumber_eq (H K r : ℝ) (c : C)
    (u : Lp ℂ 2 ν) (U : (Label → InPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x) :
    let W := F.lowerOccupations H K r u U hU hRep hSym
    (∑ k : Occ, (k.val (some (c, false)) : ℝ) * ‖W k‖ ^ 2) =
      ∫ z, ((∑ a, lowerLiveAuxiliaryFeature c (z a) : ℕ) : ℝ) * ‖F.jointValue (F.lowerScreenAngle H K r) U z‖ ^ 2 ∂μ := by
  intro W
  let G (z : Label → Point) := ((∑ a, lowerLiveAuxiliaryFeature c (z a) : ℕ) : ℝ)
  have hG : Measurable G := (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp
    (Finset.measurable_sum _ (fun a _ ↦ (measurable_lowerLiveAuxiliaryFeature c).comp (measurable_pi_apply a)))
  have hGB (z : Label → Point) : G z ≤ ((m + 1 : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    calc
      _ ≤ ∑ _ : Label, (1 : ℕ) := Finset.sum_le_sum (fun a _ ↦ by
        rcases z a with x | ⟨d, e, x⟩
        · simp [lowerLiveAuxiliaryFeature]
        · simp only [lowerLiveAuxiliaryFeature]; split <;> decide)
      _ = _ := by simp
  have hRel (σ : Equiv.Perm Label) (z : Label → Point) : G (z ∘ σ) = G z :=
    congrArg (fun n : ℕ ↦ (n : ℝ)) (Equiv.sum_comp σ (fun a ↦ lowerLiveAuxiliaryFeature c (z a)))
  have hOut := F.integral_jointOccupations_positionTest (F.lowerScreenAngle H K r) (F.measurable_lowerScreenAngle H K r)
    (F.lowerScreenAngle_physical_zero H K r) (F.lowerScreenAngle_relabel H K r) u U hU hRep hSym G hG
    (fun _ ↦ Nat.cast_nonneg _) hGB hRel (fun k _ ↦ (k.val (some (c, false)) : ℝ))
    (fun a k ha x ↦ congrArg (fun n : ℕ ↦ (n : ℝ))
      ((count_lowerLiveAuxiliaryOfAssignment c a (exchangeJoinSector a k ha x)).trans
        (congrArg (fun z : Occ ↦ z.val (some (c, false))) ha)))
  refine (Finset.sum_congr rfl (fun k _ ↦ ?_)).trans hOut
  rw [integral_const_mul, integral_lp_norm_sq]
  rfl

/-- The actual lower grouped live-auxiliary mean differs from the original chart
population by at most the original physical and auxiliary shell count. -/
theorem canonicalLower_occupations_liveNumberGap_le_shell {H K : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalLower H K) (r : ℝ) (c : C)
    (u : Lp ℂ 2 ν) (U : (Label → InPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x) :
    let W := F.lowerOccupations H K r u U hU hRep hSym
    |(∑ k : Occ, (k.val (some (c, false)) : ℝ) * ‖W k‖ ^ 2) -
      (∫ z, ((∑ a, F.lowerPhysicalChartFeature H c (z a) : ℕ) : ℝ) * ‖U z‖ ^ 2 ∂ν)| ≤
      ∫ z, ((∑ a, F.lowerShellFeature H K c (z a) : ℕ) : ℝ) * ‖U z‖ ^ 2 ∂ν := by
  intro W
  rw [F.sum_lowerOccupations_liveNumber_eq H K r c u U hU hRep hSym]
  exact F.canonicalLower_joint_realNumberGap_le_shell hK hF r c U hU ((Lp.memLp u).ae_eq hRep)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
