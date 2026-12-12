import BoseEinstein.ExchangeFillingManyChartLowerOutputKinetic

/-! The actual interacting lower exchange free-energy inequality. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private fullSpectral_weightedEnergy_hasSum from BoseEinstein.ExchangeFillingManyChartLowerKineticMoments

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (a : SideLength)
variable (input : ∀ s : Option C, FockSpectralTrial (inputSpeciesSide L M s) (.hardSphere a))

local notation "v" => (fun _ : Option C ↦ Interaction.hardSphere a)
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "Rest[" s "]" => ({t : S // t ≠ s} → ℕ)
local notation "κ" => rescaledKineticCoefficient

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- In the original lower hard-sphere Gibbs product the directional kinetic
energies are exactly the full original sector energies. -/
theorem hasSum_nativeGibbsHardSphereInputKinetic (hE : ∀ s, Summable (input s).weightedSectorEnergy) :
    HasSum (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) *
      nativeGibbsInputKineticAtSector v input (nativeGibbsTotalIndexEquiv L M v input x).1
        (nativeGibbsTotalIndexEquiv L M v input x).2)
      (∑ s, ∑' n, (input s).weightedSectorEnergy n) := by
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let E (s : Option C) (j : (input s).FullSpectralIndex) :=
    let b : Box := ⟨j.1.val, inputSpeciesSide L M s⟩
    quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (((input s).sector j.1.val j.1.property).state j.2).val)
  have hSum := hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun s ↦ (input s).fullSpectralWeight)
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
    E (fun _ _ ↦ quadraticEnergy_nonneg _ _ _) (fun s ↦ ∑' n, (input s).weightedSectorEnergy n)
    (fun s ↦ fullSpectral_weightedEnergy_hasSum (input s) (hE s))
  refine hSum.congr_fun (fun x ↦ congrArg (p x * ·) (Finset.sum_congr rfl (fun s _ ↦ ?_)))
  simp only [E, quadraticEnergy, Interaction.pairEnergy, zero_mul, integral_zero, add_zero]
  rfl

private theorem hardSphereFock_rescaledEnergyAboveKinetic_zero {M : SideLength} (a : SideLength)
    (A : FockSpectralTrial M (.hardSphere a)) (hA : Summable A.weightedSectorEnergy) :
    A.rescaledEnergyAboveKinetic = 0 := by
  rw [A.rescaledEnergyAboveKinetic_eq_pairEnergyMean hA]
  have hPair : A.pairEnergyMean = 0 := by
    unfold FockSpectralTrial.pairEnergyMean
    have h (n : ℕ) : A.weightedSectorObservable (fun _ z ↦ z.pairEnergyMean) n = 0 := by
      unfold FockSpectralTrial.weightedSectorObservable
      split <;> simp [SectorSpectralTrial.pairEnergyMean, Interaction.pairEnergy]
    simp_rw [h, tsum_zero]
  rw [hPair, mul_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2150000 in
/-- The measured lower exchange satisfies the full free-energy inequality
with retained original hard-sphere free energies, discarded kinetic free
energies, and only its actual Gibbs-weighted screening and rotation cost. -/
theorem exists_nativeGibbsLower_outputFamily_freeEnergy_le {H K r β : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (ha : a.val < min (K / 2) (2 * r)) (hβ : 0 < β) (w₀ : BoundedRepulsion) (w : C → BoundedRepulsion)
    (hNumberSq : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (nativeGibbsTotalCount L M v input x : ℝ) ^ 2))
    (hIn : ∀ s, Summable (input s).weightedSectorEnergy)
    (hCharge : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (F.nativeGibbsLowerKineticCharge v input H K r x).toReal)) :
    let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
    let p (x : Ω) := ∏ z, (input z).fullSpectralWeight (x z)
    ∃ out : ∀ s, FockSpectralTrial (side s) (lowerNativeOutputInteraction a w s),
      (∀ s, Summable (out s).weightedSectorEnergy) ∧
      (∀ s n, (out s).numberWeight n = ∑' xd : Ω × Rest[s],
        p xd.1 * ‖ψ xd.1 (exchangeFillingGradedArmCounts s n xd.2)‖ ^ 2) ∧
      (∀ s n (g : ConfigurationL2 ⟨n, side s⟩), ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' x, p x * ∑' d, exchangeFillingGradedArmProbe η s (ψ x) n g d) ∧
      (out none).rescaledFreeEnergy hβ +
        (∑ c, (out (some (c, false))).rescaledFreeEnergy hβ) +
        (∑ c, ((out (some (c, true))).rescaledFreeEnergy hβ - (out (some (c, true))).rescaledEnergyAboveKinetic)) ≤
        (∑ s, (input s).rescaledFreeEnergy hβ) +
        κ * ∑' x, p x * (F.nativeGibbsLowerKineticCharge v input H K r x).toReal := by
  intro ψ p
  have hInput := hasSum_nativeGibbsHardSphereInputKinetic a input hIn
  have hKinetic : Summable (fun x : Ω ↦ p x * F.nativeGibbsLowerKineticEnvelope v input H K r x) := by
    simpa only [nativeGibbsLowerKineticEnvelope, mul_add] using hInput.summable.add hCharge
  obtain ⟨out, hOut, hNumber, hProbe⟩ := F.exists_nativeGibbsLower_outputFamily a input hK hF hr hrL ha w₀ w hNumberSq hKinetic
  let Δ (s : S) := (out s).rescaledEnergyAboveKinetic
  let Q := ∑' x : Ω, p x * (F.nativeGibbsLowerKineticCharge v input H K r x).toReal
  have hKin := F.sum_nativeGibbsLower_outputModeMeanKinetic_le v input hK hF hr hrL w₀
    (lowerNativeOutputInteraction a w) out hKinetic hProbe
  simp_rw [nativeGibbsLowerKineticEnvelope, mul_add] at hKin
  rw [Summable.tsum_add hInput.summable hCharge, hInput.tsum_eq] at hKin
  have hSplit (s : S) : κ * (∑' n, (out s).weightedSectorEnergy n) =
      κ * (∑' k : GrandOccupation, (out s).modeProbability k * occupationKineticEnergy (side s) k.2) + Δ s := by
    unfold Δ FockSpectralTrial.rescaledEnergyAboveKinetic
    ring
  have hTotal : κ * (∑ s, ∑' n, (out s).weightedSectorEnergy n) + 0 ≤
      κ * (∑ s, ∑' n, (input s).weightedSectorEnergy n) + (κ * Q + ∑ s, Δ s) := by
    rw [Finset.mul_sum, add_zero]
    simp only [hSplit, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    calc
      _ ≤ κ * ((∑ s, ∑' n, (input s).weightedSectorEnergy n) + Q) + ∑ s, Δ s :=
        add_le_add_left (mul_le_mul_of_nonneg_left hKin rescaledKineticCoefficient_pos.le) _
      _ = _ := by ring
  have hFree := F.canonicalNativeGibbsExchange_freeEnergy_le v input true H K r
    (lowerNativeOutputInteraction a w) out hβ hIn hOut hTotal hProbe
  have hΔ₀ : Δ none = 0 := hardSphereFock_rescaledEnergyAboveKinetic_zero a (out none) (hOut none)
  have hΔL (c : C) : Δ (some (c, false)) = 0 :=
    hardSphereFock_rescaledEnergyAboveKinetic_zero a (out (some (c, false))) (hOut (some (c, false)))
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
    hΔ₀, hΔL, zero_add, add_zero] at hFree
  refine ⟨out, hOut, hNumber, hProbe, ?_⟩
  simp only [Finset.sum_sub_distrib]
  change _ + ((∑ c, (out (some (c, true))).rescaledFreeEnergy hβ) - ∑ c, Δ (some (c, true))) ≤ _ + κ * Q
  rw [Fintype.sum_option]
  linarith only [hFree]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
