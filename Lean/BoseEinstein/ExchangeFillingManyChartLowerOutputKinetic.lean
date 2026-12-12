import BoseEinstein.ExchangeFillingManyChartLowerOutputFamily
import BoseEinstein.ExchangeFillingManyChartAuxiliaryKineticReadout

/-! Exact common Gibbs kinetic accounting for the actual lower output family. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private auxiliaryPhysicalOccupationWave_apply_of_total from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "Occ[" N "]" => ExchangeOccupations S (Fintype.card (Fin N))

local instance lowerFockKineticOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The selected spectral kinetic expectations of the genuine output family
are all charged to one real kinetic graph. -/
theorem sum_nativeGibbsLower_outputModeMeanKinetic_le {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (w₀ : BoundedRepulsion) (w : S → Interaction) (out : ∀ s, FockSpectralTrial (side s) (w s))
    (hKinetic : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      F.nativeGibbsLowerKineticEnvelope v input H K r x))
    (hProbe : ∀ s n (g : ConfigurationL2 ⟨n, side s⟩),
      ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re = ∑' x : Ω,
        (∏ z, (input z).fullSpectralWeight (x z)) *
        ∑' d, exchangeFillingGradedArmProbe η s (F.nativeGibbsPhysicalExchangeWave v input true H K r x) n g d) :
    (∑ s : S, ∑' k : GrandOccupation, (out s).modeProbability k * occupationKineticEnergy (side s) k.2) ≤
      ∑' x : Ω, (∏ z, (input z).fullSpectralWeight (x z)) * F.nativeGibbsLowerKineticEnvelope v input H K r x := by
  let p (x : Ω) := ∏ z, (input z).fullSpectralWeight (x z)
  let N := nativeGibbsTotalCount L M v input
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
  have hp₀ (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hψ (x : Ω) : ψ x = auxiliaryPhysicalOccupationWave (N x) (W x) := rfl
  have hψk (x : Ω) (k : Occ[N x]) : ψ x k.val = physicalOutputSectorWave k.val (W x k).val :=
    congrArg (fun X : ExchangeFillingOccupationAmbient η ↦ X k.val) (hψ x) |>.trans
      (auxiliaryPhysicalOccupationWave_apply_of_total (N x) (W x) k)
  have hPure (x : Ω) := F.exists_nativeGibbsLower_pureArmKineticAtSector v input hK hF hr hrL
    (nativeGibbsTotalIndexEquiv L M v input x).1 (nativeGibbsTotalIndexEquiv L M v input x).2 w₀
  choose E hE hEnergy using hPure
  have hTot (x : Ω) : (∑ k : Occ[N x], ∑ t : S, E x k t) ≤ F.nativeGibbsLowerKineticEnvelope v input H K r x :=
    hEnergy x
  have h₀ (x : Ω) (k : Occ[N x]) (t : S) : 0 ≤ E x k t := by
    refine (hE x k t).nonneg (fun i ↦ mul_nonneg (occupationKineticEnergy_nonneg _ i) ?_)
    let b : Box := ⟨k.val t, side t⟩
    exact (sq_nonneg _).trans_eq (localExchangeOutputMarginal_rankOne_eq_norm
      (finiteMeasureL2HilbertBasis (volume : Measure (Configuration b)))
      (manyChartPhysicalSpectatorBasis k.val t) ((occupationBasis b) i).val _).symm
  let e (s : S) (x : Ω) := ∑ k : Occ[N x], E x k s
  have he (s : S) : Summable (fun x ↦ p x * e s x) := by
    refine hKinetic.of_nonneg_of_le (fun x ↦ mul_nonneg (hp₀ x) (Finset.sum_nonneg (fun k _ ↦ h₀ x k s))) (fun x ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum (fun t _ ↦ h₀ x k t) (Finset.mem_univ s)).trans (hTot x)) (hp₀ x)
  have hExact (s : S) :
      (∑' k : GrandOccupation, (out s).modeProbability k * occupationKineticEnergy (side s) k.2) =
        ∑' x, p x * e s x := by
    let Q (x : Ω) (k : GrandOccupation) := ∑' d, exchangeFillingGradedArmProbe η s (ψ x) k.1
      ((occupationBasis ⟨k.1, side s⟩) k.2).val d
    have hQ (x : Ω) (k : GrandOccupation) : 0 ≤ Q x k := tsum_nonneg (fun _ ↦ sq_nonneg _)
    have hRow (x : Ω) : HasSum (fun k : GrandOccupation ↦ occupationKineticEnergy (side s) k.2 * Q x k)
        (e s x) := by
      have h := hasSum_purePhysicalOccupation_grandKinetic (N x) (W x) s (fun k ↦ E x k s)
      have hDiag (k : Occ[N x]) := (hE x k s)
      unfold Q
      rw [hψ x]
      exact h (fun k ↦ by rw [← hψ x, hψk x k]; exact hDiag k)
    rw [(out s).modeMeanKinetic_eq_weighted_probe p hp₀ Q hQ (fun x ↦ (hRow x).summable)
      ((he s).congr (fun x ↦ congrArg (p x * ·) (hRow x).tsum_eq.symm))
      (fun k ↦ hProbe s k.1 ((occupationBasis ⟨k.1, side s⟩) k.2).val)]
    exact tsum_congr (fun x ↦ congrArg (p x * ·) (hRow x).tsum_eq)
  simp_rw [hExact]
  rw [← Summable.tsum_finsetSum (fun s _ ↦ he s)]
  apply Summable.tsum_le_tsum _ (summable_sum (fun s _ ↦ he s)) hKinetic
  intro x
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hp₀ x)
  exact (Finset.sum_comm (f := fun s k ↦ E x k s)).trans_le (hTot x)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
