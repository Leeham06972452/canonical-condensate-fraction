import BoseEinstein.ExchangeFillingNativeManyChartLowerCountGap

/-! The actual lower number gap in the real energy units of the filling argument. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangePositionIntegrable from BoseEinstein.LocalExchangeOutputMarginalPosition
open private measurable_lowerShellFeature from BoseEinstein.ExchangeFillingNativeManyChartLowerShell

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

private theorem nativeCountMass_eq_ofReal_integral {X I : Type*} [Fintype I] [MeasurableSpace X]
    {η : Measure (I → X)} {U : (I → X) → ℂ} (hU : MemLp U 2 η) (g : X → ℕ) (hg : Measurable g)
    {D : ℕ} (hb : ∀ x, g x ≤ D) :
    nativeCountMass η U g = ENNReal.ofReal (∫ z, ((∑ a, g (z a) : ℕ) : ℝ) * ‖U z‖ ^ 2 ∂η) := by
  let G (z : I → X) : ℝ := (∑ a, g (z a) : ℕ)
  have hG : Measurable G := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (Finset.measurable_fun_sum _ (fun a _ ↦ hg.comp (measurable_pi_apply a)))
  have hG₀ (z : I → X) : 0 ≤ G z := Nat.cast_nonneg _
  have hGB (z : I → X) : G z ≤ (Fintype.card I * D : ℕ) := by
    apply Nat.cast_le.mpr
    calc
      _ ≤ ∑ _ : I, D := Finset.sum_le_sum fun a _ ↦ hb (z a)
      _ = _ := by simp
  have h := (exchangePositionIntegrable (hU.toLp U) hG hG₀ hGB).congr
    (hU.coeFn_toLp.mono (fun x hx ↦ congrArg (fun z : ℂ ↦ G x * ‖z‖ ^ 2) hx))
  rw [ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun z ↦ mul_nonneg (hG₀ z) (sq_nonneg _))]
  exact lintegral_congr (fun z ↦ by
    rw [ENNReal.ofReal_mul (hG₀ z), mul_comm]
    simp only [G, Nat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast])

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_lowerPhysicalChartFeature (H : ℝ) (c : C) : Measurable (F.lowerPhysicalChartFeature H c) :=
  Measurable.sumElim (Measurable.ite (measurableSet_localExchangeCell L (F.physicalOrigin c) H)
    measurable_const measurable_const) measurable_const

omit [Fintype C] in
private theorem measurable_lowerLiveAuxiliaryFeature (c : C) : Measurable (lowerLiveAuxiliaryFeature (L := L) (M := M) c) :=
  Measurable.sumElim measurable_const (Measurable.ite ((measurable_fst (measurableSet_singleton c)).inter
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton false))) measurable_const measurable_const)

variable {m : ℕ}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

set_option maxHeartbeats 1600000 in
/-- The exact lower exchanged live auxiliary state differs from the original
physical chart count by at most the original shell mean in real units. -/
theorem canonicalLower_joint_realNumberGap_le_shell {H K : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalLower H K) (r : ℝ) (c : C)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) (hULp : MemLp U 2 ν) :
    let V := F.jointValue (F.lowerScreenAngle H K r) U
    let A := ∫ z, ((∑ a, lowerLiveAuxiliaryFeature c (z a) : ℕ) : ℝ) * ‖V z‖ ^ 2 ∂μ
    let B := ∫ z, ((∑ a, F.lowerPhysicalChartFeature H c (z a) : ℕ) : ℝ) * ‖U z‖ ^ 2 ∂ν
    let J := ∫ z, ((∑ a, F.lowerShellFeature H K c (z a) : ℕ) : ℝ) * ‖U z‖ ^ 2 ∂ν
    |A - B| ≤ J := by
  intro V A B J
  have hVLp : MemLp V 2 μ := F.memLp_jointValue _ (F.measurable_lowerScreenAngle H K r)
    (fun x a y h ↦ by simp only [lowerScreenAngle, h]) U hU hULp
  have hA : nativeCountMass μ V (lowerLiveAuxiliaryFeature c) = ENNReal.ofReal A :=
    nativeCountMass_eq_ofReal_integral hVLp _ (measurable_lowerLiveAuxiliaryFeature c) (D := 1) (fun z ↦ by
      rcases z with x | ⟨d, e, x⟩
      · simp [lowerLiveAuxiliaryFeature]
      · simp [lowerLiveAuxiliaryFeature]
        split <;> decide)
  have hB : nativeCountMass ν U (F.lowerPhysicalChartFeature H c) = ENNReal.ofReal B :=
    nativeCountMass_eq_ofReal_integral hULp _ (F.measurable_lowerPhysicalChartFeature H c) (D := 1) (fun z ↦ by
      rcases z with x | ⟨d, x⟩
      · simp [lowerPhysicalChartFeature]
        split <;> decide
      · simp [lowerPhysicalChartFeature])
  have hJ : nativeCountMass ν U (F.lowerShellFeature H K c) = ENNReal.ofReal J :=
    nativeCountMass_eq_ofReal_integral hULp _ (measurable_lowerShellFeature F H K c) (D := 1) (fun z ↦ by
      rcases z with x | ⟨d, x⟩ <;> simp [lowerShellFeature] <;> split <;> decide)
  have hA₀ : 0 ≤ A := integral_nonneg (fun z ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hB₀ : 0 ≤ B := integral_nonneg (fun z ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hJ₀ : 0 ≤ J := integral_nonneg (fun z ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have h := F.canonicalLower_joint_numberGap_le_shell hK hF r c U hU
  dsimp only at h
  have h1 : ENNReal.ofReal A ≤ ENNReal.ofReal (B + J) := by
    rw [ENNReal.ofReal_add hB₀ hJ₀, ← hA, ← hB, ← hJ]
    exact h.1
  have h2 : ENNReal.ofReal B ≤ ENNReal.ofReal (A + J) := by
    rw [ENNReal.ofReal_add hA₀ hJ₀, ← hA, ← hB, ← hJ]
    exact h.2
  have h1' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hB₀ hJ₀)).mp h1
  have h2' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hA₀ hJ₀)).mp h2
  rw [abs_le]
  exact ⟨by linarith only [h2'], by linarith only [h1']⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
