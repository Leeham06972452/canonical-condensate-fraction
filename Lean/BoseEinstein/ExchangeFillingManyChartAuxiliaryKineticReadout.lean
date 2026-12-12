import BoseEinstein.ExchangeFillingManyChartKineticProbeMean
import BoseEinstein.ExchangeFillingManyChartPureKineticProbe

/-! Exact Gibbs-weighted auxiliary kinetic readouts on the common actual marginal probes. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "μ" => outputSpeciesVolume L M (C := C)

local instance kineticReadoutOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- Every actual auxiliary kinetic diagonal contributes exactly its
canonical Gibbs weight to the measured kinetic of the true Fock marginal. -/
theorem exact_auxiliaryMixedKinetic_of_physicalProbes {I : Type} (N : I → ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (c : C) (d : Bool)
    {v : Interaction} (out : FockSpectralTrial M v) :
    let t : S := some (c, d)
    let ψ (i : I) := auxiliaryPhysicalOccupationWave (N i) (W i)
    let Occ (i : I) := ExchangeOccupations S (Fintype.card (Fin (N i)))
    ∀ (E : ∀ i, Occ i → ℝ),
      (∀ i k, HasSum (fun a : Occupation (k.val t) ↦ occupationKineticEnergy M a *
        (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val t)
          (exchangeSectorArmWave η k.val t (ψ i k.val))
          (localExchangeRankOne ((occupationBasis ⟨k.val t, M⟩) a).val)).re) (E i k)) →
      Summable (fun i ↦ p i * ∑ k : Occ i, E i k) →
      (∀ n (u : ConfigurationL2 ⟨n, M⟩), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' i, p i * ∑' r, exchangeFillingGradedArmProbe η t (ψ i) n u r) →
      rescaledKineticCoefficient * (∑' k : GrandOccupation, out.modeProbability k * occupationKineticEnergy M k.2) =
        ∑' i, p i * (rescaledKineticCoefficient * ∑ k : Occ i, E i k) := by
  intro t ψ Occ E hE hSummable hProbe
  let Q (i : I) (a : GrandOccupation) := ∑' r,
    exchangeFillingGradedArmProbe η t (ψ i) a.1 ((occupationBasis ⟨a.1, M⟩) a.2).val r
  have hQ (i : I) (a : GrandOccupation) : 0 ≤ Q i a := tsum_nonneg (fun _ ↦ sq_nonneg _)
  have hRows (i : I) : HasSum (fun a ↦ occupationKineticEnergy M a.2 * Q i a) (∑ k : Occ i, E i k) :=
    hasSum_purePhysicalOccupation_grandKinetic (N i) (W i) t (E i) (hE i)
  have hDiag := out.modeMeanKinetic_eq_weighted_probe p hp Q hQ (fun i ↦ (hRows i).summable)
    (hSummable.congr (fun i ↦ congrArg (p i * ·) (hRows i).tsum_eq.symm))
    (fun a ↦ hProbe a.1 ((occupationBasis ⟨a.1, M⟩) a.2).val)
  rw [hDiag, ← tsum_mul_left]
  exact tsum_congr (fun i ↦ by rw [(hRows i).tsum_eq]; ring)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
