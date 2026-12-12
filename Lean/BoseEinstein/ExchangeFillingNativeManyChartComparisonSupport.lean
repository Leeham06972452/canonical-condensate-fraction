import BoseEinstein.ExchangeFillingNativeManyChartPlateauPositions
import BoseEinstein.ExchangeFillingNativeManyChartLp

/-! Original hard-core pair exclusion survives on every actual upper auxiliary plateau. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Coord" => Fin 3 → ℝ
local notation "Label" => Fin (m + 1)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)

omit [Fintype C] in
private theorem measurable_upperOutputPlateauPosition (c : C) {A : Set Coord} (hA : MeasurableSet A) :
    Measurable (F.upperOutputPlateauPosition c A) := by
  apply Measurable.sumElim measurable_const
  have hX : Measurable (fun z : C × Bool × Torus M ↦ localExchangeLift M (F.auxiliaryOrigin c) z.2.2) :=
    (measurePreserving_localExchangeLift M (F.auxiliaryOrigin c)).measurable.comp (measurable_snd.comp measurable_snd)
  exact Measurable.ite ((measurable_fst (measurableSet_singleton c)).inter
    (((measurable_fst.comp measurable_snd) (measurableSet_singleton false)).inter (hX hA)))
    (measurable_inr.comp hX) measurable_const

private def plateauActive : Unit ⊕ Coord → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
private def plateauCoordinate : Unit ⊕ Coord → Coord := Sum.elim (fun _ ↦ 0) id

private def plateauClosePair (L : SideLength) (o : Torus L) (r : ℝ) (a b : Label)
    (z : Label → Unit ⊕ Coord) : ℝ :=
  if plateauActive (z a) = true ∧ plateauActive (z b) = true ∧
      torusDistance L (localExchangeProject L o (plateauCoordinate (z a)))
        (localExchangeProject L o (plateauCoordinate (z b))) ≤ r then 1 else 0

private theorem measurable_plateauClosePair (L : SideLength) (o : Torus L) (r : ℝ) (a b : Label) :
    Measurable (plateauClosePair L o r a b) := by
  have hp : Measurable plateauActive := Measurable.sumElim measurable_const measurable_const
  have hx : Measurable (localExchangeProject L o ∘ plateauCoordinate) :=
    (continuous_localExchangeProject L o).measurable.comp (Measurable.sumElim measurable_const measurable_id)
  exact Measurable.ite (((hp.comp (measurable_pi_apply a)) (measurableSet_singleton true)).inter
    (((hp.comp (measurable_pi_apply b)) (measurableSet_singleton true)).inter
      (measurableSet_le ((continuous_torusDistance L).measurable.comp
        ((hx.comp (measurable_pi_apply a)).prodMk (hx.comp (measurable_pi_apply b)))) measurable_const)))
    measurable_const measurable_const

set_option maxHeartbeats 2300000 in
/-- Every pair in the actual retained auxiliary plateau inherits the
original physical hard-core exclusion under the simultaneous upper screen. -/
theorem ae_canonicalUpper_joint_auxiliaryPlateau_exclusion {K r : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalUpper K) (hr : r < 3 * K / 2) (c : C)
    (θ : Label → (Label → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hCore : ∀ᵐ z ∂ν, U z = 0 ∨ ∀ a b : Label, a ≠ b → ∀ x y : Torus L,
      z a = .inl x → z b = .inl y → r < torusDistance L x y) :
    ∀ᵐ z ∂μ, F.jointValue θ U z = 0 ∨ ∀ a b : Label, a ≠ b → ∀ x y : Torus M,
      z a = .inr (c, false, x) → z b = .inr (c, false, y) →
      localExchangeLift M (F.auxiliaryOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2) →
      localExchangeLift M (F.auxiliaryOrigin c) y ∈ localExchangeInset (5 * K) (3 * K / 2) →
      r < torusDistance M x y := by
  let A := localExchangeInset (5 * K) (3 * K / 2)
  let I := F.upperInputPlateauPosition c A
  let O := F.upperOutputPlateauPosition c A
  let V := F.jointValue θ U
  have hA : MeasurableSet A := measurableSet_localExchangeInset _ _
  have hO : Measurable O := F.measurable_upperOutputPlateauPosition c hA
  have hV : Measurable V := F.measurable_jointValue θ hθ U hU
  have hOne (a b : Label) : ∀ᵐ z ∂μ, a ≠ b →
      ENNReal.ofReal (‖V z‖ ^ 2) * ENNReal.ofReal (plateauClosePair L (F.physicalOrigin c) r a b (fun j ↦ O (z j))) = 0 := by
    by_cases hab : a = b
    · exact Eventually.of_forall (fun _ h ↦ (h hab).elim)
    let G := plateauClosePair L (F.physicalOrigin c) r a b
    have hG := measurable_plateauClosePair L (F.physicalOrigin c) r a b
    have hG₀ (p : Label → Unit ⊕ Coord) : 0 ≤ G p := ite_nonneg zero_le_one le_rfl
    have hEq := F.lintegral_canonicalUpper_joint_plateauPositions hK hF c (Subset.rfl (s := A)) hA
      θ hθ hPhysical U hU G hG hG₀
    have hZero : (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ O (z a))) ∂μ) = 0 := by
      refine hEq.trans (Eq.trans (lintegral_congr_ae ?_) lintegral_zero)
      filter_upwards [hCore] with z hz
      change ENNReal.ofReal (‖U z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ I (z a))) = 0
      rcases hz with hz | hz
      · simp [hz]
      · rcases ha : z a with x | xd <;> rcases hb : z b with y | yd
        · have hFar := hz a b hab x y ha hb
          by_cases hx : localExchangeLift L (F.physicalOrigin c) x ∈ A <;>
            by_cases hy : localExchangeLift L (F.physicalOrigin c) y ∈ A <;>
            simp [G, I, plateauClosePair, plateauActive, plateauCoordinate, upperInputPlateauPosition, ha, hb, hx, hy, hFar.not_ge]
        · simp [G, I, plateauClosePair, plateauActive, upperInputPlateauPosition, hb]
        · simp [G, I, plateauClosePair, plateauActive, upperInputPlateauPosition, ha]
        · simp [G, I, plateauClosePair, plateauActive, upperInputPlateauPosition, ha, hb]
    have hm : Measurable (fun z : Label → Point ↦ ENNReal.ofReal (‖V z‖ ^ 2) *
        ENNReal.ofReal (G (fun a ↦ O (z a)))) :=
      (ENNReal.measurable_ofReal.comp (hV.norm.pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp (hG.comp (Measurable.of_eval fun a ↦ hO.comp (measurable_pi_apply a))))
    exact ((lintegral_eq_zero_iff hm).mp hZero).mono (fun _ hz _ ↦ hz)
  filter_upwards [ae_all_iff.mpr (fun a ↦ ae_all_iff.mpr (hOne a))] with z hz
  by_cases hzV : V z = 0
  · exact Or.inl hzV
  right
  intro a b hab x y ha hb hx hy
  by_contra! hDist
  have hL : 5 * K ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hClose : torusDistance L
      (localExchangeProject L (F.physicalOrigin c) (localExchangeLift M (F.auxiliaryOrigin c) x))
      (localExchangeProject L (F.physicalOrigin c) (localExchangeLift M (F.auxiliaryOrigin c) y)) ≤ r := by
    have h := (localExchangeProject_torusDistance_le_iff L (F.physicalOrigin c) hL hr hx
      (localExchangeInset_subset (by positivity) hy)).2
    apply h
    apply (localExchangeProject_torusDistance_le_iff M (F.auxiliaryOrigin c) hM hr hx
      (localExchangeInset_subset (by positivity) hy)).1
    simpa only [localExchangeProject_lift] using hDist
  have hProof := hz a b hab
  have hx' : localExchangeLift M (F.auxiliaryOrigin c) x ∈ A := hx
  have hy' : localExchangeLift M (F.auxiliaryOrigin c) y ∈ A := hy
  have hBad : plateauClosePair L (F.physicalOrigin c) r a b (fun j ↦ O (z j)) = 1 := by
    simp [O, upperOutputPlateauPosition, plateauClosePair, plateauActive, plateauCoordinate, ha, hb, hx', hy', hClose]
  rw [hBad, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_eq_zero] at hProof
  exact (not_le_of_gt (pow_pos (norm_pos_iff.mpr hzV) 2)) hProof

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
