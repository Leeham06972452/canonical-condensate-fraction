import BoseEinstein.ExchangeFillingManyChartIdealLocalKineticCost
import BoseEinstein.ExchangeFillingManyChartParameterizedAngularCost
/-! The true upper Gibbs kinetic weight is local in the physical coarse geometry. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private tsum_manyChartIdealInput_physicalTest hasSum_manyChartIdealInput_auxiliaryCount
  from BoseEinstein.ExchangeFillingManyChartIdealWeightedNumberDeviation

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b v)

local notation "Label" => ManyChartIdealInputLabel s C

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The original physical chart count and original ideal input mean bound
the exact angular cost of the simultaneous upper Gibbs exchange. -/
theorem tsum_manyChartIdealUpperKineticCharge_le_screen_add_active_of_angularWeight
    (A : ℝ) (hRot : ∀ (c : C) (j : Fin 3) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β → ∀ x,
      F.angularWeight c j x ≤ ENNReal.ofReal ((A / (β - α)) ^ 2) * F.collarIndicator c α β x) :
    ∀ (w : BoundedRepulsion) (hb : 0 < b.particles) {β u K r : ℝ},
      0 < β → 0 < u → 0 < K → F.IsCanonicalUpper K → 0 < r → 6 * r < b.side.val → 6 * r < M.val →
      let P := manyChartIdealInputWeight (C := C) s M β u
      (∑' j : Label, ENNReal.ofReal (P j) * manyChartIdealUpperKineticCharge s F K r w hb j) ≤
        (∑' j : Label, ENNReal.ofReal (P j) * manyChartIdealUpperScreenCharge s F K r w hb j) +
        ENNReal.ofReal ((A / K) ^ 2) * (3 * ((∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂manyChartPhysicalPositionLaw s) +
          ENNReal.ofReal (Fintype.card C * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)))) := by
  intro w hb β u K r hβ hu hK hF hr hrL hrM P
  let B := ENNReal.ofReal ((A / K) ^ 2)
  let g := localExchangePositionCount F.physicalChartUnion
  let H (j : Label) := ∫⁻ z, g z ∂manyChartPhysicalPurePositionLaw s j.1
  let N (j : Label) := ∑ c, (idealExchangeInputNumber (j.2 c) : ℝ≥0∞)
  let q (j : Label) := ENNReal.ofReal (P j)
  have hBound (j : Label) : manyChartIdealUpperKineticCharge s F K r w hb j ≤
      manyChartIdealUpperScreenCharge s F K r w hb j + B * (3 * (H j + N j)) := by
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let E := manyChartIdealInputLabels hb j.2
    let U := manyChartIdealInputJet s M w j
    let V := (symmetricProductJetAt b.side M k E U).1
    let Z := symmetricProductInputRepresentative b.side M k E U
    let μ := Measure.pi (fun _ : Fin (manyChartIdealInputLastLabel (b := b) j.2 + 1) ↦ inputVolume C b.side M)
    have hRep : V =ᵐ[μ] Z := symmetricProductInputRepresentative_ae b.side M k E U
    have hθ := F.sum_lintegral_upperKineticWeight_le_screenGradient_add_active_of_angularWeight A hRot hK hF hr hrL hrM (fun x ↦ V x) (Lp.stronglyMeasurable V).measurable
    have hG := F.lintegral_symmetricProduct_inputActiveNumber_eq k E U
      (manyChartIdealInputJet_isBosonic s M w j) (norm_manyChartIdealInputJet_wave s M w j)
    have hRead : (∫⁻ x, ENNReal.ofReal (‖V x‖ ^ 2) * ENNReal.ofReal
        ((manyChartIdealInputLastLabel (b := b) j.2 + 1 : ℕ) - ∑ i, (F.remotePhysicalFeature (x i) : ℝ)) ∂μ) =
        H j + N j := by
      refine (lintegral_congr_ae (hRep.mono (fun x hx ↦ ?_))).trans (hG.trans ?_)
      · rw [hx]
      · apply congrArg₂ (· + ·) _ rfl
        unfold H
        rw [manyChartPhysicalPurePositionLaw,
          lintegral_map (measurable_localExchangePositionCount F.measurableSet_physicalChartUnion)
            (measurable_coherentPosition_mk b.particles)]
        rfl
    exact hθ.trans_eq (congrArg (fun x ↦ manyChartIdealUpperScreenCharge s F K r w hb j + B * (3 * x)) hRead)
  have hH := tsum_manyChartIdealInput_physicalTest (C := C) (M := M) s g hβ hu
  have hNum : (∑' j, q j * N j) = ENNReal.ofReal
      (Fintype.card C * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) := by
    have hSum := hasSum_manyChartIdealInput_auxiliaryCount (C := C) (M := M) s hβ hu
    rw [← hSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg
      (manyChartIdealInputWeight_nonneg s M β u j) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) hSum.summable]
    apply tsum_congr
    intro j
    rw [ENNReal.ofReal_mul (manyChartIdealInputWeight_nonneg s M β u j),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
    rfl
  calc
    _ ≤ ∑' j : Label, q j * (manyChartIdealUpperScreenCharge s F K r w hb j + B * (3 * (H j + N j))) :=
      ENNReal.tsum_le_tsum fun j ↦ mul_le_mul_of_nonneg_left (hBound j) zero_le
    _ = (∑' j : Label, q j * manyChartIdealUpperScreenCharge s F K r w hb j) +
          B * (3 * ((∑' j, q j * H j) + ∑' j, q j * N j)) := by
      simp only [mul_add, ENNReal.tsum_add]
      congr 1
      simp_rw [show ∀ j : Label, q j * (B * (3 * H j)) = B * (3 * (q j * H j)) from fun _ ↦ by ac_rfl,
        show ∀ j : Label, q j * (B * (3 * N j)) = B * (3 * (q j * N j)) from fun _ ↦ by ac_rfl,
        ENNReal.tsum_mul_left]
    _ = _ := by rw [hH, hNum]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein


