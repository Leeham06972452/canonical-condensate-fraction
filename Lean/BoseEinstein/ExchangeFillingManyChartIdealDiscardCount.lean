import BoseEinstein.ExchangeFillingNativeManyChartUpperDiscardProduct
import BoseEinstein.ExchangeFillingManyChartUpperIdealScreen

/-! Actual outgoing discarded count has the cubic local screen bound. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private ofReal_integral_exchange_count from BoseEinstein.ExchangeCoarseUpperNativePlateauReadout
open private lintegral_manyChartIdealInputJet_pair lintegral_manyChartPhysicalIdeal_pair tsum_manyChartIdealInputWeight_pair
  from BoseEinstein.ExchangeFillingManyChartUpperIdealScreen
open private isClosed_exchangeFillingNativeUpperScreenRegion from BoseEinstein.ExchangeFillingNativeScreenGradient

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction}
variable (F : ExchangeFillingNativeChartFamily C b.side M) (s : SectorSpectralTrial b v)

local notation "I" => ManyChartIdealInputLabel s C
local notation "S" => Option (C × Bool)
local notation "Ideal" => ℕ × ExcitedOccupation
local instance idealUpperDiscardCountFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- Exact mean total discarded count of one normalized original Gibbs product. -/
def manyChartIdealUpperPureDiscardCount (K r : ℝ) (w : BoundedRepulsion) (hb : 0 < b.particles) (j : I) : ℝ :=
  let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
  let W := manyChartIdealUpperOutput F K r s w hb j
  ∑ k : ExchangeOccupations S (Fintype.card (Fin N)), (∑ c : C, (k.val (some (c, true)) : ℝ)) * ‖W k‖ ^ 2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem ofReal_manyChartIdealUpperPureDiscardCount_eq {K r : ℝ}
    (w : BoundedRepulsion) (hb : 0 < b.particles) (j : I) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let E := manyChartIdealInputLabels hb j.2
    let U := manyChartIdealInputJet s M w j
    ENNReal.ofReal (F.manyChartIdealUpperPureDiscardCount s K r w hb j) =
      ∫⁻ x, ENNReal.ofReal (∑ a : Fin N, Real.sin (F.upperScreenAngle K r a x) ^ 2) *
        ENNReal.ofReal (‖(symmetricProductJetAt b.side M k E U).1 x‖ ^ 2) ∂Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M) := by
  intro N k E U
  let ν := Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M)
  let θ := F.upperScreenAngle (ι := Fin N) K r
  let Z := (symmetricProductJetAt b.side M k E U).1
  let Z₀ := symmetricProductInputRepresentative b.side M k E U
  let g (x : Fin N → ExchangeFillingManyChartInputPoint C b.side M) := ∑ a, Real.sin (θ a x) ^ 2
  have hg : Measurable g := Finset.measurable_fun_sum _ (fun a _ ↦
    (Real.continuous_sin.measurable.comp (F.measurable_upperScreenAngle K r a)).pow_const 2)
  have hg₀ (x) : 0 ≤ g x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hB (x) : g x ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun _ _ ↦ Real.sin_sq_le_one _)
      _ = _ := by simp
  have hRep : Z =ᵐ[ν] Z₀ := symmetricProductInputRepresentative_ae b.side M k E U
  have hCore : F.manyChartIdealUpperPureDiscardCount s K r w hb j = ∫ x, g x * ‖Z₀ x‖ ^ 2 ∂ν :=
    F.sum_jointOccupations_discardedNumber_eq θ (F.measurable_upperScreenAngle K r)
      (F.upperScreenAngle_physical_zero K r) (F.upperScreenAngle_relabel K r) Z Z₀
      (measurable_symmetricProductInputRepresentative b.side M k E U) hRep
      (symmetricProductInputRepresentative_symmetric b.side M k E U)
  rw [hCore, ofReal_integral_exchange_count Z hRep g hg hg₀ hB]
  apply lintegral_congr_ae
  filter_upwards [hRep] with x hx
  rw [← hx, mul_comm]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The exact total discarded population has cubic probability of the
screening radius, in the genuinely occupied canonical-ideal ensemble. -/
theorem tsum_manyChartIdealUpperPureDiscardCount_le {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hSmall : 3 * r ≤ K / 16) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let P := manyChartPhysicalPositionLaw s
    let ρ := massiveIdealBoxDensity M β u
    (∑' j : I, ENNReal.ofReal (manyChartIdealInputWeight s M β u j) *
      ENNReal.ofReal (F.manyChartIdealUpperPureDiscardCount s K r w hb j)) ≤
      ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) *
        (∑ c, (ENNReal.ofReal ρ *
          (∫⁻ X, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) X ∂P) +
          ENNReal.ofReal (2 * ρ ^ 2) * volume (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K))) := by
  intro P ρ
  let Q := weylDisplacedThermalPosition M hβ hu 0
  let : IsProbabilityMeasure P := isProbabilityMeasure_manyChartPhysicalPositionLaw s
  let g (c : C) := F.upperScreenCollision K r c
  have hL (c : C) : 5 * K ≤ b.side.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hg (c : C) : Measurable (g c) := F.measurable_upperScreenCollision hK c (hL c) (hM c)
  let H (c : C) (i : s.Index) (a : Ideal) :=
    ∫⁻ z, g c z ∂((manyChartPhysicalPurePositionLaw s i).prod (manyChartIdealOccupationPositionLaw M a))
  let p (j : I) := ENNReal.ofReal (manyChartIdealInputWeight s M β u j)
  have hPure (j : I) : ENNReal.ofReal (F.manyChartIdealUpperPureDiscardCount s K r w hb j) ≤ ∑ c, H c j.1 (j.2 c) := by
    rw [F.ofReal_manyChartIdealUpperPureDiscardCount_eq s w hb j]
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let E := manyChartIdealInputLabels hb j.2
    let U := manyChartIdealInputJet s M w j
    exact (F.lintegral_symmetricProduct_upperScreenLoss_le_collision k hK hr hF hSmall E U
      (manyChartIdealInputJet_isBosonic s M w j) (norm_manyChartIdealInputJet_wave s M w j)).trans_eq
        (Finset.sum_congr rfl (fun c _ ↦ lintegral_manyChartIdealInputJet_pair s w j c (g c) (hg c)))
  have hMean (c : C) : (∑' j : I, p j * H c j.1 (j.2 c)) = ∫⁻ z, g c z ∂(P.prod Q) := by
    exact (tsum_manyChartIdealInputWeight_pair s (H c) c hβ hu).trans
      (lintegral_manyChartPhysicalIdeal_pair s (g c) hβ hu).symm
  calc
    _ ≤ ∑' j : I, p j * ∑ c, H c j.1 (j.2 c) :=
      ENNReal.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hPure j) zero_le)
    _ = ∑ c, ∫⁻ z, g c z ∂(P.prod Q) := by
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      exact Finset.sum_congr rfl (fun c _ ↦ hMean c)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      have hW := (isClosed_exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) (hL c) hK).measurableSet
      have hV := (isClosed_exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) (hM c) hK).measurableSet
      exact lintegral_localExchangeIdealScreenCollision_le M P hβ hu hW hV
        (measurable_localExchangeTransport b.side M (F.physicalOrigin c) (F.auxiliaryOrigin c))
        (show 0 ≤ 3 * r by positivity)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

