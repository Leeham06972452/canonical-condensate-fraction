import BoseEinstein.ExchangeFillingManyChartLowerPureArmKinetic
import BoseEinstein.ExchangeFillingManyChartAuxiliaryFock
import BoseEinstein.ExchangeFillingManyChartCanonicalPhysicalFreeEnergy

/-! The actual bounded interacting lower auxiliary and discarded Fock marginals. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide L M t)))
local notation "Ω" => GibbsProductIndex L M v input
local instance lowerAuxiliaryKineticOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every actual lower auxiliary or discarded periodic kinetic diagonal is
summable with its native pure energy envelope. -/
theorem nativeGibbsLower_auxiliaryKineticDiagonal_le {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (w : BoundedRepulsion) (x : Ω) (c : C) (d : Bool) :
    let N := nativeGibbsTotalCount L M v input x
    let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r x
    let Occ := ExchangeOccupations S (Fintype.card (Fin N))
    (∀ k : Occ, Summable (auxiliaryArmKineticDiagonal c d k.val (W k).val)) ∧
       (∑ k : Occ, ∑' a, auxiliaryArmKineticDiagonal c d k.val (W k).val a) ≤
          F.nativeGibbsLowerKineticEnvelope v input H K r x := by
  intro N W Occ
  let y := nativeGibbsTotalIndexEquiv L M v input x
  let t : S := some (c, d)
  obtain ⟨E, hE, hTot⟩ := F.exists_nativeGibbsLower_pureArmKineticAtSector v input hK hF hr hrL y.1 y.2 w
  change (∑ q, ∑ s, E q s) ≤ F.nativeGibbsLowerKineticEnvelope v input H K r x at hTot
  have hD (k : Occ) : HasSum (auxiliaryArmKineticDiagonal c d k.val (W k).val) (E k t) :=
    (hE k t).congr_fun (fun a ↦ auxiliaryArmKineticDiagonal_eq_physical c d k.val (W k).val
      (manyChartPhysicalSpectatorBasis k.val t) a)
  have hE₀ (k : Occ) (s : S) : 0 ≤ E k s := by
    rw [← (hE k s).tsum_eq]
    apply tsum_nonneg
    intro a
    apply mul_nonneg (occupationKineticEnergy_nonneg _ a)
    let u := ((occupationBasis ⟨k.val s, outputSpeciesSide L M s⟩) a).val
    let f := exchangeSectorArmWave η k.val s (physicalOutputSectorWave k.val (W k).val)
    have he := localExchangeOutputMarginal_rankOne_eq_norm (finiteMeasureL2HilbertBasis
      (volume : Measure (Configuration ⟨k.val s, outputSpeciesSide L M s⟩))) (manyChartPhysicalSpectatorBasis k.val s) u f
    exact (sq_nonneg (‖partialInnerProductL u f‖)).trans_eq he.symm
  refine ⟨fun k ↦ (hD k).summable, ?_⟩
  calc
    _ = ∑ k : Occ, E k t := Finset.sum_congr rfl (fun k _ ↦ (hD k).tsum_eq)
    _ ≤ ∑ k : Occ, ∑ s : S, E k s := Finset.sum_le_sum (fun k _ ↦ Finset.single_le_sum (fun s _ ↦ hE₀ k s) (Finset.mem_univ t))
    _ ≤ _ := hTot

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1650000 in
/-- Realize both true lower auxiliary arms by finite-energy bounded-interaction
Fock spectra. Their tests are exactly the probes of the common native Gibbs
exchange, so these outputs can be used directly in the joint entropy bound. -/
theorem exists_nativeGibbsLower_auxiliaryFock {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (w : C → Bool → BoundedRepulsion)
    (hNumberSq : Summable (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) *
      (nativeGibbsTotalCount L M v input x : ℝ) ^ 2))
    (hKinetic : Summable (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) *
      F.nativeGibbsLowerKineticEnvelope v input H K r x)) :
    ∃ out : ∀ c d, FockSpectralTrial M (.bounded (w c d)),
      (∀ c d, Summable (out c d).weightedSectorEnergy) ∧
      ∀ c d n (g : ConfigurationL2 ⟨n, M⟩),
        ((out c d).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
          ∑' x : Ω, (∏ s, (input s).fullSpectralWeight (x s)) * ∑' j,
            exchangeFillingGradedArmProbe η (some (c, d)) (F.nativeGibbsPhysicalExchangeWave v input true H K r x) n g j := by
  let N := nativeGibbsTotalCount L M v input
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  have hp₀ (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun s _ ↦ (input s).fullSpectralWeight_nonneg _)
  have hp : HasSum p 1 := hasSum_exchangeFillingFiniteProductWeight _
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
  have hN : Summable (fun x ↦ p x * (N x : ℝ)) := (nativeGibbsTotalCount_hasSum v input).summable
  have hW (x : Ω) : ‖W x‖ = 1 := F.norm_nativeGibbsLowerOccupationsAtLabel v input H K r x
  have hExist (c : C) (d : Bool) := exists_auxiliaryMixedTrial_with_physicalProbes c d N p hp₀ hp hN hNumberSq W hW (w c d)
  choose out hEnergy hProbe using fun c d ↦ hExist c d
    (fun z ↦ (F.nativeGibbsLower_auxiliaryKineticDiagonal_le v input hK hF hr hrL (w c d) z.1 c d).1 z.2)
    (summable_auxiliaryArmKineticDiagonal_weighted c d N p hp₀ W (F.nativeGibbsLowerKineticEnvelope v input H K r)
      (fun x ↦ (F.nativeGibbsLower_auxiliaryKineticDiagonal_le v input hK hF hr hrL (w c d) x c d).2) hKinetic).1
  exact ⟨out, hEnergy, hProbe⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
