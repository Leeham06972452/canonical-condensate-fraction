import BoseEinstein.ExchangeFillingEntropyWave
import BoseEinstein.ExchangeFillingIdealInputFreeEnergy

/-! Entropy of the actual canonical-ideal Gibbs input to the upper exchange. -/
namespace BoseEinstein

open InnerProductSpace
open scoped InnerProductSpace BigOperators

noncomputable section

variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The entropy of the exact massive ideal occupation probabilities. -/
def idealExchangeInputEntropy (L : SideLength) (β u : ℝ) : ℝ :=
  ∑' x, Real.negMulLog (displacedThermalWeight L β u x)

/-- The ideal occupation free energy in the rescaled kinetic units. -/
def idealExchangeInputFreeEnergy (L : SideLength) (β u : ℝ) : ℝ :=
  (∑' x, displacedThermalWeight L β u x * idealExchangeInputKinetic L x) -
    idealExchangeInputEntropy L β u / β

/-- The ideal input number mean in the same occupation representation. -/
def idealExchangeInputMeanParticles (L : SideLength) (β u : ℝ) : ℝ :=
  ∑' x, displacedThermalWeight L β u x * (idealExchangeInputNumber x : ℝ)

theorem idealExchangeInputEntropy_summable (L : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun x ↦ Real.negMulLog (displacedThermalWeight L β u x)) := by
  simpa only [Real.negMulLog, neg_mul] using (idealExchangeInputFreeEnergy_eq L hβ hu).2.2.1

theorem idealExchangeInputFreeEnergy_add_mass (L : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    idealExchangeInputFreeEnergy L β u + u * idealExchangeInputMeanParticles L β u =
      -(massiveIdealLogPartition L β u / β) := by
  simpa only [idealExchangeInputFreeEnergy, idealExchangeInputEntropy, idealExchangeInputMeanParticles,
    Real.negMulLog, neg_mul] using (idealExchangeInputFreeEnergy_eq L hβ hu).2.2.2

/-- The product of canonical physical and exact ideal auxiliary weights has the
sum of their entropies. -/
theorem exchangeFillingIdealGibbsInputEntropy_hasSum
    {b : Box} {v : Interaction} (U : SectorSpectralTrial b v) (T : Temperature)
    (L : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun q : U.Index × (ℕ × ExcitedOccupation) ↦
      Real.negMulLog (U.weight q.1 * displacedThermalWeight L β u q.2))
      (U.entropy + idealExchangeInputEntropy L β u) :=
  localExchangeInputEntropy_hasSum U.weight_nonneg (fun x ↦ (displacedThermalWeight_pos L β u x).le)
    U.weight_sum (displacedThermalWeight_hasSum L hβ hu) (U.canonicalFreeEnergy_le T).2.1
    (idealExchangeInputEntropy_summable L hβ hu)

/-- Subadditivity with exact ideal input weights and the three physical
output marginals. -/
theorem exchangeFillingIdealGibbsInputEntropy_le {D : Type*}
    {b : Box} {Lph M : SideLength} {v₁ vph vaux vdisc : Interaction}
    (input : SectorSpectralTrial b v₁)
    (physical : FockSpectralTrial Lph vph) (retained : FockSpectralTrial M vaux)
    (discarded : FockSpectralTrial M vdisc) (T : Temperature)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (B : HilbertBasis (I × (J × D)) ℂ H)
    (ψ : input.Index × (ℕ × ExcitedOccupation) → H) (hψ : Orthonormal ℂ ψ)
    (hPhysical : Summable physical.weightedSectorEnergy)
    (hRetained : Summable retained.weightedSectorEnergy)
    (hDiscarded : Summable discarded.weightedSectorEnergy) :
    let p : input.Index × (ℕ × ExcitedOccupation) → ℝ :=
      fun a ↦ input.weight a.1 * displacedThermalWeight M β u a.2
    ExchangeFillingMarginal physical B ψ p (Equiv.refl _) →
    ExchangeFillingMarginal retained B ψ p (localExchangeAuxTraceIndex I J D) →
    ExchangeFillingMarginal discarded B ψ p (localExchangeDiscardTraceIndex I J D) →
    input.entropy + idealExchangeInputEntropy M β u ≤ physical.entropy + retained.entropy + discarded.entropy := by
  intro p Q R S
  have hAux₀ (x : ℕ × ExcitedOccupation) : 0 ≤ displacedThermalWeight M β u x :=
    (displacedThermalWeight_pos M β u x).le
  have hAux := displacedThermalWeight_hasSum M hβ hu
  have hProd := exchangeFillingIdealGibbsInputEntropy_hasSum input T M hβ hu
  have hp (a : input.Index × (ℕ × ExcitedOccupation)) : 0 ≤ p a :=
    mul_nonneg (input.weight_nonneg a.1) (hAux₀ a.2)
  have hP : HasSum p 1 := localExchangeInputWeight_hasSum input.weight_nonneg hAux₀ input.weight_sum hAux
  have hQ := hasSum_localExchangeMarginalWeight B ψ hψ.norm_eq_one p hp hP (Equiv.refl _)
  have hR := hasSum_localExchangeMarginalWeight B ψ hψ.norm_eq_one p hp hP
    (localExchangeAuxTraceIndex I J D)
  have hS := hasSum_localExchangeMarginalWeight B ψ hψ.norm_eq_one p hp hP
    (localExchangeDiscardTraceIndex I J D)
  have hEqQ := Q.entropy_hasSum T hPhysical
  have hEqR := R.entropy_hasSum T hRetained
  have hEqS := S.entropy_hasSum T hDiscarded
  have h := localExchangeEntropy_le_output_marginals B ψ hψ p hp hP hProd.summable
    _ _ _ hQ.2 hR.2 hS.2 hEqQ.summable hEqR.summable hEqS.summable hQ.1 hR.1 hS.1
  rw [hProd.tsum_eq, hEqQ.tsum_eq, hEqR.tsum_eq, hEqS.tsum_eq] at h
  exact h

end
end BoseEinstein
