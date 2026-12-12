import BoseEinstein.ExchangeFillingNativeManyChartLowerShell
import BoseEinstein.ExchangeFillingNativeManyChartGridOccupations

/-! The exact lower exchange number disparity is bounded by the original physical and auxiliary shell. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private measurable_upperInputPlateauFeature from BoseEinstein.ExchangeFillingNativeManyChartPlateauLaw
open private upperOutputPlateauFeature_eq_indicator from BoseEinstein.ExchangeFillingNativeManyChartPlateauCount

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation:max "P" H:arg K:arg => (localExchangeInset H (3 * K))

/-- The full original physical chart count, excluding every auxiliary particle. -/
def lowerPhysicalChartFeature (H : ℝ) (c : C) : InputPoint → ℕ
  | .inl x => if x ∈ localExchangeCell L (F.physicalOrigin c) H then 1 else 0
  | .inr _ => 0

/-- The full outgoing live auxiliary count in one specified native chart. -/
def lowerLiveAuxiliaryFeature (c : C) : Point → ℕ
  | .inl _ => 0
  | .inr (d, b, _) => if d = c ∧ b = false then 1 else 0

/-- Positive number test of one coordinate feature in the actual wave intensity. -/
def nativeCountMass {X ι : Type*} [Fintype ι] [MeasurableSpace X]
    (η : Measure (ι → X)) (U : (ι → X) → ℂ) (g : X → ℕ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * ∑ a, (g (z a) : ℝ≥0∞) ∂η

private theorem nativeCountMass_mono {X ι : Type*} [Fintype ι] [MeasurableSpace X]
    (η : Measure (ι → X)) (U : (ι → X) → ℂ) {g h : X → ℕ} (hgh : ∀ z, g z ≤ h z) :
    nativeCountMass η U g ≤ nativeCountMass η U h :=
  lintegral_mono fun z ↦ mul_le_mul le_rfl (Finset.sum_le_sum fun a _ ↦ Nat.cast_le.mpr (hgh (z a)))
    zero_le zero_le

private theorem nativeCountMass_add {X ι : Type*} [Fintype ι] [MeasurableSpace X]
    (η : Measure (ι → X)) {U : (ι → X) → ℂ} (hU : Measurable U) {g h : X → ℕ} (hg : Measurable g) :
    nativeCountMass η U (fun z ↦ g z + h z) = nativeCountMass η U g + nativeCountMass η U h := by
  have hG : Measurable (fun z : ι → X ↦ ENNReal.ofReal (‖U z‖ ^ 2) * ∑ a, (g (z a) : ℝ≥0∞)) :=
    (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul (Finset.measurable_sum _ fun a _ ↦
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp (hg.comp (measurable_pi_apply a)))
  unfold nativeCountMass
  simp_rw [Nat.cast_add, Finset.sum_add_distrib, mul_add]
  exact lintegral_add_left hG _

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem lowerPhysicalChartFeature_bounds {H K : ℝ} (hK : 0 < K) (c : C) (z : InputPoint) :
    F.upperInputPlateauFeature c (P H K) z ≤ F.lowerPhysicalChartFeature H c z ∧
      F.lowerPhysicalChartFeature H c z ≤ F.upperInputPlateauFeature c (P H K) z + F.lowerShellFeature H K c z := by
  rcases z with x | ⟨d, x⟩
  · by_cases hP : localExchangeLift L (F.physicalOrigin c) x ∈ P H K
    · have hC : x ∈ localExchangeCell L (F.physicalOrigin c) H := localExchangeInset_subset (by positivity) hP
      simp [upperInputPlateauFeature, lowerPhysicalChartFeature, lowerShellFeature, hP, hC]
    · by_cases hC : x ∈ localExchangeCell L (F.physicalOrigin c) H <;>
        simp [upperInputPlateauFeature, lowerPhysicalChartFeature, lowerShellFeature, hP, hC]
  · simp [upperInputPlateauFeature, lowerPhysicalChartFeature]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem lowerLiveAuxiliaryFeature_bounds (H K : ℝ) (c : C) (z : Point) :
    F.upperOutputPlateauFeature c (P H K) z ≤ lowerLiveAuxiliaryFeature c z ∧
      lowerLiveAuxiliaryFeature c z ≤ F.upperOutputPlateauFeature c (P H K) z + F.lowerShellFeature H K c (forgetRoute z) := by
  rcases z with x | ⟨d, b, x⟩
  · simp [upperOutputPlateauFeature, lowerLiveAuxiliaryFeature]
  · by_cases hd : d = c
    · subst d
      cases b <;> by_cases hP : localExchangeLift M (F.auxiliaryOrigin c) x ∈ P H K <;>
        simp [upperOutputPlateauFeature, lowerLiveAuxiliaryFeature, lowerShellFeature, forgetRoute, hP]
    · simp [upperOutputPlateauFeature, lowerLiveAuxiliaryFeature, hd]

variable {m : ℕ}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

/-- The actual live auxiliary output and original full physical chart differ
in number expectation by at most the original physical-plus-auxiliary shell mass. -/
theorem canonicalLower_joint_numberGap_le_shell {H K : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalLower H K) (r : ℝ) (c : C)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) :
    let V := F.jointValue (F.lowerScreenAngle H K r) U
    let A := nativeCountMass μ V (lowerLiveAuxiliaryFeature c)
    let B := nativeCountMass ν U (F.lowerPhysicalChartFeature H c)
    let J := nativeCountMass ν U (F.lowerShellFeature H K c)
    A ≤ B + J ∧ B ≤ A + J := by
  intro V A B J
  let Pout := F.upperOutputPlateauFeature c (P H K)
  let Pin := F.upperInputPlateauFeature c (P H K)
  let Sout := F.lowerShellFeature H K c ∘ forgetRoute
  let Sin := F.lowerShellFeature H K c
  have hPₘ : MeasurableSet (P H K) := measurableSet_localExchangeInset H _
  have hPin : Measurable Pin := measurable_upperInputPlateauFeature F c hPₘ
  have hPout : Measurable Pout := by
    have he : Pout = fun z ↦ if z ∈ F.upperOutputPlateauSet c (P H K) then 1 else 0 :=
      funext (upperOutputPlateauFeature_eq_indicator F c (P H K))
    rw [he]
    exact Measurable.ite (F.measurableSet_upperOutputPlateauSet c hPₘ) measurable_const measurable_const
  have hV : Measurable V := F.measurable_jointValue _ (F.measurable_lowerScreenAngle H K r) U hU
  have hp : nativeCountMass μ V Pout = nativeCountMass ν U Pin := by
    simpa only [nativeCountMass, V, Pout, Pin, Nat.cast_sum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      F.lintegral_canonicalLower_joint_plateauNumber hK hF r c U hU
  have hs : nativeCountMass μ V Sout = nativeCountMass ν U Sin := by
    simpa only [nativeCountMass, V, Sout, Sin, Function.comp_apply, Nat.cast_sum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      F.lintegral_canonicalLower_joint_shellNumber hK hF r c U hU
  have hOutLow : nativeCountMass μ V Pout ≤ A := nativeCountMass_mono μ V
    (fun z ↦ (F.lowerLiveAuxiliaryFeature_bounds H K c z).1)
  have hInLow : nativeCountMass ν U Pin ≤ B := nativeCountMass_mono ν U
    (fun z ↦ (F.lowerPhysicalChartFeature_bounds hK c z).1)
  have hOutHi : A ≤ nativeCountMass μ V Pout + nativeCountMass μ V Sout :=
    (nativeCountMass_mono μ V (fun z ↦ (F.lowerLiveAuxiliaryFeature_bounds H K c z).2)).trans_eq
      (nativeCountMass_add μ hV hPout)
  have hInHi : B ≤ nativeCountMass ν U Pin + nativeCountMass ν U Sin :=
    (nativeCountMass_mono ν U (fun z ↦ (F.lowerPhysicalChartFeature_bounds hK c z).2)).trans_eq
      (nativeCountMass_add ν hU hPin)
  rw [hp, hs] at hOutHi
  rw [← hp] at hInHi
  exact ⟨hOutHi.trans (add_le_add hInLow le_rfl), hInHi.trans (add_le_add hOutLow le_rfl)⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
