import BoseEinstein.ExchangeFillingManyChartLowerHardSphereFock
import BoseEinstein.ExchangeFillingManyChartLowerKineticMoments
import BoseEinstein.ExchangeFillingManyChartFockNumberProbes

/-! The true mixed lower Gibbs ensemble on the physical, retained and discarded arms. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private auxiliaryPhysicalOccupationWave_apply_of_total from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (a : SideLength)
variable (input : ∀ s : Option C, FockSpectralTrial (inputSpeciesSide L M s) (.hardSphere a))

local notation "v" => (fun _ : Option C ↦ Interaction.hardSphere a)
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "Rest[" s "]" => ({t : S // t ≠ s} → ℕ)

/-- The hard-sphere interaction on every retained arm and a bounded
nonnegative repulsion on each discarded auxiliary torus. -/
def lowerNativeOutputInteraction (a : SideLength) (w : C → BoundedRepulsion) : Option (C × Bool) → Interaction
  | none => .hardSphere a
  | some (_, false) => .hardSphere a
  | some (c, true) => .bounded (w c)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1650000 in
/-- All physical outputs of the simultaneous lower Gibbs exchange admit
spectral states with the exact shared entropy probes and occupation masses. -/
theorem exists_nativeGibbsLower_outputFamily {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (ha : a.val < min (K / 2) (2 * r)) (w₀ : BoundedRepulsion) (w : C → BoundedRepulsion)
    (hNumberSq : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (nativeGibbsTotalCount L M v input x : ℝ) ^ 2))
    (hKinetic : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      F.nativeGibbsLowerKineticEnvelope v input H K r x)) :
    let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
    let p (x : Ω) := ∏ z, (input z).fullSpectralWeight (x z)
    ∃ out : ∀ s, FockSpectralTrial (side s) (lowerNativeOutputInteraction a w s),
      (∀ s, Summable (out s).weightedSectorEnergy) ∧
      (∀ s n, (out s).numberWeight n = ∑' xd : Ω × Rest[s],
        p xd.1 * ‖ψ xd.1 (exchangeFillingGradedArmCounts s n xd.2)‖ ^ 2) ∧
      (∀ s n (g : ConfigurationL2 ⟨n, side s⟩), ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' x, p x * ∑' d, exchangeFillingGradedArmProbe η s (ψ x) n g d) := by
  intro ψ p
  obtain ⟨disc, hDisc, hProbeDisc⟩ := F.exists_nativeGibbsLower_auxiliaryFock v input hK hF hr hrL
    (fun c _ ↦ w c) hNumberSq hKinetic
  have hArms (s : S) : ∃ out : FockSpectralTrial (side s) (lowerNativeOutputInteraction a w s),
      Summable out.weightedSectorEnergy ∧
      ∀ n (g : ConfigurationL2 ⟨n, side s⟩), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' x, p x * ∑' d, exchangeFillingGradedArmProbe η s (ψ x) n g d := by
    rcases s with (_ | ⟨c, _ | _⟩)
    · obtain ⟨out, _, hE, hP⟩ := F.exists_nativeGibbsLower_liveHardSphereFock a input hK hF hr hrL ha w₀ hKinetic
        none (fun _ h ↦ nomatch h)
      exact ⟨out, hE.summable, hP⟩
    · obtain ⟨out, _, hE, hP⟩ := F.exists_nativeGibbsLower_liveHardSphereFock a input hK hF hr hrL ha w₀ hKinetic
        (some (c, false)) (fun _ h ↦ Bool.false_ne_true (congrArg Prod.snd (Option.some.inj h)))
      exact ⟨out, hE.summable, hP⟩
    · exact ⟨disc c true, hDisc c true, hProbeDisc c true⟩
  choose out hE hProbe using hArms
  have hp₀ (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hp : HasSum p 1 := hasSum_exchangeFillingFiniteProductWeight _
    (fun z ↦ (input z).fullSpectralWeight_nonneg) (fun z ↦ (input z).fullSpectralWeight_hasSum)
  have hψ (x : Ω) : ‖ψ x‖ ≤ 1 := ((F.orthonormal_nativeGibbsPhysicalExchangeWave v input true H K r).norm_eq_one x).le
  have hBos (x : Ω) (k : S → ℕ) : ψ x k ∈ exchangeBosonicSector η k := by
    let N := nativeGibbsTotalCount L M v input x
    by_cases hk : (∑ t, k t) = N
    · let q : ExchangeOccupations S (Fintype.card (Fin N)) := ⟨k, hk.trans (Fintype.card_fin _).symm⟩
      let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r x
      have hQ : ψ x k = physicalOutputSectorWave k (W q).val := auxiliaryPhysicalOccupationWave_apply_of_total N W q
      exact hQ.symm ▸ physicalOutputSectorWave_mem_bosonic k (W q)
    · rw [F.nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne v input true H K r x k hk]
      exact Submodule.zero_mem _
  refine ⟨out, hE, fun s n ↦ ?_, hProbe⟩
  exact numberWeight_eq_exchangeFillingGradedArmMass side s (out s) ψ p hp₀ hp.summable hψ hBos
    (I := fun z ↦ finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η (exchangeFillingGradedArmCounts s z.1 z.2) s))
    (fun n d ↦ manyChartPhysicalSpectatorBasis (exchangeFillingGradedArmCounts s n d) s) (hProbe s) n

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
