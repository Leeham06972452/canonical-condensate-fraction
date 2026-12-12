import BoseEinstein.ExchangeFillingManyChartUpperIdealScreen
import BoseEinstein.ExchangeFillingManyChartUniformDerivatives

/-! Native Gibbs screening energy with a fixed universal derivative constant. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

open private lintegral_manyChartIdealInputJet_pair lintegral_manyChartPhysicalIdeal_pair tsum_manyChartIdealInputWeight_pair
  from BoseEinstein.ExchangeFillingManyChartUpperIdealScreen
open private isClosed_exchangeFillingNativeUpperScreenRegion from BoseEinstein.ExchangeFillingNativeScreenGradient

noncomputable section

local notation "Ideal" => ℕ × ExcitedOccupation

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {v : Interaction} {M : SideLength} (s : SectorSpectralTrial b v)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1750000 in
/-- On the actual many-chart massive ideal Gibbs curve, both types of screening
cost at most a universal constant times the radius and the original chart populations. -/
theorem tsum_manyChartIdealUpperScreenCharge_le_of_pointwise
    (D : ℝ) (hD : 0 ≤ D)
    (hDPoint : ∀ (F : ExchangeFillingNativeChartFamily C b.side M)
      (c : C) {K r : ℝ}, 0 < K → 5 * K ≤ b.side.val → 5 * K ≤ M.val → 0 < r →
      6 * r < b.side.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      ∀ z : CoherentPositionConfiguration (Torus b.side) × CoherentPositionConfiguration (Torus M),
      ENNReal.ofReal (exchangeFillingNativeFullScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)) z.1 z.2) ≤
      ENNReal.ofReal (D / r ^ 2) * F.upperScreenCollision K r c z) :
    ∀ (F : ExchangeFillingNativeChartFamily C b.side M) (w : BoundedRepulsion)
      (hb : 0 < b.particles) {β u K r : ℝ}, 0 < β → 0 < u → 0 < K → F.IsCanonicalUpper K →
      0 < r → 6 * r < b.side.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      let ρ := massiveIdealBoxDensity M β u
      (∑' j : ManyChartIdealInputLabel s C, ENNReal.ofReal (manyChartIdealInputWeight s M β u j) *
        manyChartIdealUpperScreenCharge s F K r w hb j) ≤
        ENNReal.ofReal ((108 * Real.pi * D) * r) * ∑ c, (ENNReal.ofReal ρ *
          (∫⁻ X, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) X
            ∂manyChartPhysicalPositionLaw s) +
          ENNReal.ofReal (2 * ρ ^ 2) * volume (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K)) := by
  intro F w hb β u K r hβ hu hK hF hr hrL hrM hSmall ρ
  let P := manyChartPhysicalPositionLaw s
  let Q := weylDisplacedThermalPosition M hβ hu 0
  let : IsProbabilityMeasure P := isProbabilityMeasure_manyChartPhysicalPositionLaw s
  let g (c : C) := F.upperScreenCollision K r c
  have hL (c : C) : 5 * K ≤ b.side.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hg (c : C) : Measurable (g c) := F.measurable_upperScreenCollision hK c (hL c) (hM c)
  let H (c : C) (i : s.Index) (a : Ideal) :=
    ∫⁻ z, g c z ∂((manyChartPhysicalPurePositionLaw s i).prod (manyChartIdealOccupationPositionLaw M a))
  let W (j : ManyChartIdealInputLabel s C) := ENNReal.ofReal (manyChartIdealInputWeight s M β u j)
  let A (j : ManyChartIdealInputLabel s C) := manyChartIdealUpperScreenCharge s F K r w hb j
  let S := ENNReal.ofReal (D / r ^ 2)
  have hPure (j : ManyChartIdealInputLabel s C) : A j ≤ ∑ c, S * H c j.1 (j.2 c) := by
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let E := manyChartIdealInputLabels hb j.2
    let U := manyChartIdealInputJet s M w j
    exact (F.lintegral_upperScreenGradient_le_collisions_of_pointwise k D
      (fun c ↦ hDPoint F c hK (hL c) (hM c) hr hrL hrM hSmall) E U
      (manyChartIdealInputJet_isBosonic s M w j) (norm_manyChartIdealInputJet_wave s M w j) hK hF hr hrL hrM).trans_eq
        (Finset.sum_congr rfl (fun c _ ↦ congrArg (S * ·) (lintegral_manyChartIdealInputJet_pair s w j c (g c) (hg c))))
  have hMean (c : C) :
      (∑' j : ManyChartIdealInputLabel s C, W j * H c j.1 (j.2 c)) = ∫⁻ z, g c z ∂(P.prod Q) := by
    rw [tsum_manyChartIdealInputWeight_pair s (H c) c hβ hu]
    exact (lintegral_manyChartPhysicalIdeal_pair s (g c) hβ hu).symm
  calc
    _ ≤ ∑' j : ManyChartIdealInputLabel s C, W j * ∑ c, S * H c j.1 (j.2 c) :=
      ENNReal.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hPure j) zero_le)
    _ = ∑ c, S * ∫⁻ z, g c z ∂(P.prod Q) := by
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro c _
      simp_rw [show ∀ j : ManyChartIdealInputLabel s C, W j * (S * H c j.1 (j.2 c)) =
        S * (W j * H c j.1 (j.2 c)) from fun j ↦ by ac_rfl]
      rw [ENNReal.tsum_mul_left, hMean c]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      let Wc := exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K
      let Vc := exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K
      have hW := (isClosed_exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) (hL c) hK).measurableSet
      have hV := (isClosed_exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) (hM c) hK).measurableSet
      have hCollision := lintegral_localExchangeIdealScreenCollision_le M P hβ hu hW hV
        (measurable_localExchangeTransport b.side M (F.physicalOrigin c) (F.auxiliaryOrigin c))
        (show 0 ≤ 3 * r by positivity)
      calc
        _ ≤ S * (ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) * (ENNReal.ofReal ρ *
            (∫⁻ X, localExchangePositionCount Wc X ∂P) + ENNReal.ofReal (2 * ρ ^ 2) * volume Vc)) :=
          mul_le_mul_of_nonneg_left hCollision zero_le
        _ = _ := by
          have hFactor : D / r ^ 2 * (4 * Real.pi * (3 * r) ^ 3) = (108 * Real.pi * D) * r := by
            field_simp
            ring
          dsimp only [S, Wc, Vc, P]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hFactor]


end
end BoseEinstein


