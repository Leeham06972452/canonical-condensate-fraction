import BoseEinstein.ExchangeFillingManyChartLowerBoundedInputEnergy

/-! The actual lower bounded free-energy comparison with its original pair interactions. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private auxiliaryPhysicalOccupationWave_apply_of_total from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "κ" => rescaledKineticCoefficient
local notation "B[" n "," s "]" => Box.mk n (side s)
local notation "Occ[" n "]" => ExchangeOccupations S (Fintype.card (Fin n))

/-- Exact interaction expectation of a bounded output arm, in the actual
joint physical Cartesian occupation coordinates. -/
def nativeGibbsLowerBoundedPairExpectation (H K r : ℝ) (s : S) (w : BoundedRepulsion) : ℝ :=
  let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
  ∑' z : Ω × (S → ℕ), (∏ t, (input t).fullSpectralWeight (z.1 t)) *
    ∫ y, (Interaction.bounded w).pairEnergy B[z.2 s,s] (y s) * ‖ψ z.1 z.2 y‖ ^ 2 ∂exchangeSectorMeasure η z.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1750000 in
/-- The physical bounded pair expectation reads only the exact original
total-number occupation blocks of that exchanged wave. -/
theorem nativeGibbsLowerBoundedPairExpectation_eq_occupation (H K r : ℝ) (s : S) (w : BoundedRepulsion) :
    let N := nativeGibbsTotalCount L M v input
    let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
    F.nativeGibbsLowerBoundedPairExpectation v input H K r s w =
      ∑' z : Σ x : Ω, Occ[N x], (∏ t, (input t).fullSpectralWeight (z.1 t)) *
        ∫ y, (Interaction.bounded w).pairEnergy B[z.2.val s,s] (y s) *
          ‖physicalOutputSectorWave z.2.val (W z.1 z.2).val y‖ ^ 2 ∂exchangeSectorMeasure η z.2.val := by
  intro N W
  let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
  let p (x : Ω) := ∏ t, (input t).fullSpectralWeight (x t)
  let U : Set (Ω × (S → ℕ)) := {z | (∑ t, z.2 t) = N z.1}
  let f (z : Ω × (S → ℕ)) := p z.1 *
    ∫ y, (Interaction.bounded w).pairEnergy B[z.2 s,s] (y s) * ‖ψ z.1 z.2 y‖ ^ 2 ∂exchangeSectorMeasure η z.2
  have hKeep : Function.support f ⊆ Set.range (fun z : U ↦ z.val) := by
    intro z hz
    by_cases h : z ∈ U
    · exact ⟨⟨z, h⟩, rfl⟩
    · exfalso
      apply hz
      have hz0 := F.nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne v input true H K r z.1 z.2 h
      unfold f
      change ψ z.1 z.2 = 0 at hz0
      rw [hz0]
      have hZ : (∫ y, (Interaction.bounded w).pairEnergy B[z.2 s,s] (y s) *
          ‖(0 : ExchangeSectorL2 η z.2) y‖ ^ 2 ∂exchangeSectorMeasure η z.2) = 0 := by
        calc
          _ = ∫ _ : ExchangeSectorPositions (fun t ↦ Torus (side t)) z.2, (0 : ℝ) ∂exchangeSectorMeasure η z.2 :=
            integral_congr_ae ((Lp.coeFn_zero ℂ 2 (exchangeSectorMeasure η z.2)).mono (fun y hy ↦ by
              change (0 : ExchangeSectorL2 η z.2) y = (0 : ℂ) at hy
              rw [hy, norm_zero, zero_pow (by decide), mul_zero]))
          _ = _ := integral_zero _ _
      rw [hZ, mul_zero]
  let e : (Σ x : Ω, Occ[N x]) ≃ U :=
    { toFun := fun z ↦ ⟨(z.1, z.2.val), z.2.property.trans (Fintype.card_fin _)⟩
      invFun := fun z ↦ ⟨z.val.1, ⟨z.val.2, z.property.trans (Fintype.card_fin _).symm⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑' z : Ω × (S → ℕ), f z := rfl
    _ = ∑' z : U, f z.val := (Subtype.val_injective.tsum_eq hKeep).symm
    _ = ∑' z : Σ x : Ω, Occ[N x], f (e z).val := (e.tsum_eq (fun z : U ↦ f z.val)).symm
    _ = _ := by
      apply tsum_congr
      intro z
      have h : ψ z.1 z.2.val = physicalOutputSectorWave z.2.val (W z.1 z.2).val :=
        auxiliaryPhysicalOccupationWave_apply_of_total (N z.1) (W z.1) z.2
      change p z.1 * (∫ y, (Interaction.bounded w).pairEnergy B[z.2.val s,s] (y s) *
          ‖ψ z.1 z.2.val y‖ ^ 2 ∂exchangeSectorMeasure η z.2.val) = _
      rw [h]

/-- Lower live arms keep the same bounded repulsion as the original
physical and auxiliary factors. Discarded arms have independent repulsions. -/
def lowerNativeBoundedOutputRepulsion (w : BoundedRepulsion) (d : C → BoundedRepulsion) : S → BoundedRepulsion
  | none => w
  | some (_, false) => w
  | some (c, true) => d c

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- The actual bounded lower family obeys the full original free-energy
inequality once the native lower pair contraction is read on the output. -/
theorem exists_nativeGibbsLower_boundedOutputFamily_freeEnergy_le_of_pair {H K r β : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (hβ : 0 < β) (w : BoundedRepulsion) (discard : C → BoundedRepulsion)
    (hNumberSq : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (nativeGibbsTotalCount L M v input x : ℝ) ^ 2))
    (hIn : ∀ s, Summable (input s).weightedSectorEnergy)
    (hCharge : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (F.nativeGibbsLowerKineticCharge v input H K r x).toReal))
    (hPair : F.nativeGibbsLowerBoundedPairExpectation v input H K r none w +
      (∑ c, F.nativeGibbsLowerBoundedPairExpectation v input H K r (some (c, false)) w) ≤
      ∑ s, (input s).pairEnergyMean) :
    let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
    let p (x : Ω) := ∏ z, (input z).fullSpectralWeight (x z)
    let wOut (s : S) := Interaction.bounded (lowerNativeBoundedOutputRepulsion w discard s)
    ∃ out : ∀ s, FockSpectralTrial (side s) (wOut s),
      (∀ s, Summable (out s).weightedSectorEnergy) ∧
      (∀ s n, (out s).numberWeight n = F.nativeGibbsLowerArmNumberMass v input H K r s n) ∧
      (∀ s n (g : ConfigurationL2 B[n,s]), ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' x, p x * ∑' d, exchangeFillingGradedArmProbe η s (ψ x) n g d) ∧
      (out none).rescaledFreeEnergy hβ + (∑ c, (out (some (c, false))).rescaledFreeEnergy hβ) +
        (∑ c, ((out (some (c, true))).rescaledFreeEnergy hβ - (out (some (c, true))).rescaledEnergyAboveKinetic)) ≤
        (∑ s, (input s).rescaledFreeEnergy hβ) +
        κ * ∑' x, p x * (F.nativeGibbsLowerKineticCharge v input H K r x).toReal := by
  intro ψ p wOut
  have hInput := hasSum_nativeGibbsInputKinetic_eq_energy_sub_pair v input hIn
  have hKinetic : Summable (fun x : Ω ↦ p x * F.nativeGibbsLowerKineticEnvelope v input H K r x) := by
    simpa only [nativeGibbsLowerKineticEnvelope, mul_add] using hInput.summable.add hCharge
  obtain ⟨out, hNumber, hE, hProbe, _, hAbove⟩ := F.exists_nativeGibbsLower_boundedOutputFamily v input
    hK hF hr hrL w (lowerNativeBoundedOutputRepulsion w discard) hNumberSq hKinetic
  have hOut (s : S) : Summable (out s).weightedSectorEnergy := (hE s).summable
  let Δ (s : S) := (out s).rescaledEnergyAboveKinetic
  let Q := ∑' x : Ω, p x * (F.nativeGibbsLowerKineticCharge v input H K r x).toReal
  let P := ∑ s, (input s).pairEnergyMean
  let disc := ∑ c : C, Δ (some (c, true))
  have hPair' : (∑ s, Δ s) ≤ κ * P + disc := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    have hNone : Δ none = κ * F.nativeGibbsLowerBoundedPairExpectation v input H K r none w := hAbove none
    have hLive (c : C) : Δ (some (c, false)) =
        κ * F.nativeGibbsLowerBoundedPairExpectation v input H K r (some (c, false)) w := hAbove (some (c, false))
    rw [hNone]
    simp_rw [hLive, ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hPair rescaledKineticCoefficient_pos.le
    rw [mul_add] at h
    change _ ≤ _ + disc
    linarith only [h]
  have hKin := F.sum_nativeGibbsLower_outputModeMeanKinetic_le v input hK hF hr hrL w wOut out hKinetic hProbe
  simp_rw [nativeGibbsLowerKineticEnvelope, mul_add] at hKin
  rw [Summable.tsum_add hInput.summable hCharge, hInput.tsum_eq] at hKin
  have hSplit (s : S) : κ * (∑' n, (out s).weightedSectorEnergy n) =
      κ * (∑' k : GrandOccupation, (out s).modeProbability k * occupationKineticEnergy (side s) k.2) + Δ s := by
    unfold Δ FockSpectralTrial.rescaledEnergyAboveKinetic
    ring
  have hEnergy : κ * (∑ s, ∑' n, (out s).weightedSectorEnergy n) + 0 ≤
      κ * (∑ s, ∑' n, (input s).weightedSectorEnergy n) + (κ * Q + disc) := by
    rw [Finset.mul_sum, add_zero]
    simp only [hSplit, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    have hKineq := mul_le_mul_of_nonneg_left hKin rescaledKineticCoefficient_pos.le
    simp only [mul_add, mul_sub] at hKineq
    dsimp only [P, Q] at hPair' ⊢
    linarith only [hKineq, hPair']
  have hFree := F.canonicalNativeGibbsExchange_freeEnergy_le v input true H K r wOut out hβ hIn hOut hEnergy hProbe
  refine ⟨out, hOut, hNumber, hProbe, ?_⟩
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
    add_zero] at hFree
  simp only [Finset.sum_sub_distrib, Fintype.sum_option]
  change _ + ((∑ c, (out (some (c, true))).rescaledFreeEnergy hβ) - disc) ≤ _ + κ * Q
  linarith only [hFree]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
