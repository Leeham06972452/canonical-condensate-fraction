import BoseEinstein.ExchangeFillingNativeManyChartLowerPlateau

/-! Exact lower-exchange shell mass across the physical and both auxiliary arms. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private coefficient destination sineCoefficient partner
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private lowerPhysicalSine_inset lowerAuxiliarySine_inset
  from BoseEinstein.ExchangeFillingNativeManyChartLowerScreen

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation:max "P" H:arg K:arg => (localExchangeInset H (3 * K))

/-- The original shell count includes physical particles in the chart shell and
all particles in the associated auxiliary torus outside its exchange plateau. -/
def lowerShellFeature (H K : ℝ) (c : C) : InputPoint → ℕ
  | .inl x => if x ∈ localExchangeCell L (F.physicalOrigin c) H ∧
      localExchangeLift L (F.physicalOrigin c) x ∉ P H K then 1 else 0
  | .inr (d, x) => if d = c ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∉ P H K then 1 else 0

omit [Fintype C] in
private theorem measurable_lowerShellFeature [MeasurableSpace C] [MeasurableSingletonClass C]
    (H K : ℝ) (c : C) : Measurable (F.lowerShellFeature H K c) := by
  apply Measurable.sumElim
  · exact Measurable.ite ((measurableSet_localExchangeCell L (F.physicalOrigin c) H).inter
      ((measurePreserving_localExchangeLift L (F.physicalOrigin c)).measurable
        (measurableSet_localExchangeInset H (3 * K))).compl) measurable_const measurable_const
  · exact Measurable.ite ((measurable_fst (measurableSet_singleton c)).inter
      ((((measurePreserving_localExchangeLift M (F.auxiliaryOrigin c)).measurable.comp measurable_snd)
        (measurableSet_localExchangeInset H (3 * K))).compl)) measurable_const measurable_const

set_option maxHeartbeats 1800000 in
private theorem lowerShellFeature_transition {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (c : C) (y : Point) (j : Option C) (hj : coefficient F j y ≠ 0) :
    F.lowerShellFeature H K c (forgetRoute (destination F j y)) = F.lowerShellFeature H K c (forgetRoute y) := by
  cases j with
  | none => rfl
  | some e =>
    rcases y with x | ⟨d, b, x⟩
    · have hCell : x ∈ localExchangeCell L (F.physicalOrigin e) H :=
        localExchangeInset_subset hK (lowerPhysicalSine_inset F hK hF e x hj)
      let t := localExchangeTransport L M (F.physicalOrigin e) (F.auxiliaryOrigin e) x
      change (if e = c ∧ localExchangeLift M (F.auxiliaryOrigin c) t ∉ P H K then 1 else 0) =
        if x ∈ localExchangeCell L (F.physicalOrigin c) H ∧ localExchangeLift L (F.physicalOrigin c) x ∉ P H K then 1 else 0
      by_cases hce : e = c
      · subst e
        have hM : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
        rw [localExchangeLift_transport L M _ _ hM hCell]
        simp [hCell]
      · have hDis := F.physicalDisjoint hce
        change Disjoint (localExchangeCell L (F.physicalOrigin e) (F.H e))
          (localExchangeCell L (F.physicalOrigin c) (F.H c)) at hDis
        rw [hF.1 e, hF.1 c] at hDis
        have hNot := Set.disjoint_left.mp hDis hCell
        simp [hce, hNot]
    · cases b
      · have hde : d = e := by
          by_contra h
          apply hj
          simp [coefficient, sineCoefficient, h]
        subst e
        have hCell : x ∈ localExchangeCell M (F.auxiliaryOrigin d) H :=
          localExchangeInset_subset hK (lowerAuxiliarySine_inset F hK hF d x hj)
        let t := localExchangeTransport M L (F.auxiliaryOrigin d) (F.physicalOrigin d) x
        have hL : H ≤ L.val := hF.1 d ▸ F.physicalFits d
        have hT : t ∈ localExchangeCell L (F.physicalOrigin d) H :=
          localExchangeTransport_mem M L _ _ hL hCell
        change (if t ∈ localExchangeCell L (F.physicalOrigin c) H ∧
            localExchangeLift L (F.physicalOrigin c) t ∉ P H K then 1 else 0) =
          if d = c ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∉ P H K then 1 else 0
        by_cases hdc : d = c
        · subst d
          rw [localExchangeLift_transport M L _ _ hL hCell]
          simp [hT]
        · have hDis := F.physicalDisjoint hdc
          change Disjoint (localExchangeCell L (F.physicalOrigin d) (F.H d))
            (localExchangeCell L (F.physicalOrigin c) (F.H c)) at hDis
          rw [hF.1 d, hF.1 c] at hDis
          have hNot := Set.disjoint_left.mp hDis hT
          simp [hdc, hNot]
      · exact (hj (by simp [coefficient, sineCoefficient])).elim

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable {m : ℕ}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

/-- The original shell mass is exactly the total output shell mass after
forgetting the discard flags, for every actual lower chart simultaneously. -/
theorem lintegral_canonicalLower_joint_shellNumber {H K : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalLower H K) (r : ℝ) (c : C)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue (F.lowerScreenAngle H K r) U z‖ ^ 2) *
      ENNReal.ofReal ((∑ a, F.lowerShellFeature H K c (forgetRoute (z a)) : ℕ) : ℝ) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
        ENNReal.ofReal ((∑ a, F.lowerShellFeature H K c (z a) : ℕ) : ℝ) ∂ν := by
  let G (z : Fin (m + 1) → ℕ) : ℝ := (∑ a, z a : ℕ)
  exact F.lintegral_jointValue_feature (F.lowerShellFeature H K c) (F.lowerShellFeature H K c ∘ forgetRoute)
    (F.measurable_lowerShellFeature H K c) (F.lowerShellFeature_transition hK hF c) (F.lowerScreenAngle H K r)
    (F.measurable_lowerScreenAngle H K r) (fun x a t h ↦ by simp only [lowerScreenAngle, h])
    U hU G (measurable_of_countable _) (fun _ ↦ Nat.cast_nonneg _)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
