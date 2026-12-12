import BoseEinstein.LocalExchangeEntropyMarginals
import BoseEinstein.FockHusimiSpectralCost
import BoseEinstein.CanonicalExchangeFreeEnergyBalance

/-!
# Entropy and free energy of the exchange outputs

The measured spectra of the three genuine partial traces control the input
entropy. Passing from the full spectra to the sector description preserves
the entropy contributions of both particle number and the individual sectors.
-/

namespace BoseEinstein

open InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

open private exchangeReindexWave exchangeOccupationProjector
  inner_exchangeOccupationProjector from BoseEinstein.LocalExchangeEntropyMarginals
open private FockSpectralTrial.fullSpectralShannon_hasSum from BoseEinstein.FockHusimiSpectralCost
open private mixedLocalExpectation_summable from BoseEinstein.LocalStateCompactness

variable {K Ω I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Trace out the spectator factors in the selected product coordinates. -/
def exchangeFillingReducedExpectation (B : HilbertBasis Ω ℂ H) (ψ : K → H)
    (p : K → ℝ) (e : I × J ≃ Ω) : LocalExpectation (OccupationAmplitudes I) :=
  restrictOccupationExpectation
    (mixedLocalExpectation p (fun k ↦ exchangeReindexWave e (B.repr (ψ k))))

set_option maxHeartbeats 700000 in
private theorem hasSum_exchangeFillingMarginalEntropy {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (B : HilbertBasis Ω ℂ H) (ψ : K → H) (p : K → ℝ) (e : I × J ≃ Ω)
    (A : HilbertBasis I ℂ (PeriodicBosonicFock L)) (inc : s.FullSpectralIndex ↪ I)
    (hInc : ∀ a, A (inc a) = s.fullSpectralVector a)
    (hMarginal : exchangeFillingReducedExpectation B ψ p e =
      mixedLocalExpectation s.fullSpectralWeight (A.repr ∘ s.fullSpectralVector)) :
    HasSum (fun i ↦ Real.negMulLog (localExchangeMarginalWeight B ψ p e i)) s.entropy := by
  classical
  let q := localExchangeMarginalWeight B ψ p e
  have hq (i : I) : q i = ∑' a, if inc a = i then s.fullSpectralWeight a else 0 := by
    change (exchangeFillingReducedExpectation B ψ p e (exchangeOccupationProjector i)).re = _
    rw [hMarginal, mixedLocalExpectation_apply _ _ s.fullSpectralWeight_nonneg
      s.fullSpectralWeight_hasSum.summable (fun a ↦ by
        simpa only [Function.comp_apply, LinearIsometryEquiv.norm_map,
          s.orthonormal_fullSpectralVector.norm_eq_one] using (le_refl (1 : ℝ)))]
    have hs : Summable (fun a ↦ if inc a = i then s.fullSpectralWeight a else 0) :=
      s.fullSpectralWeight_hasSum.summable.of_nonneg_of_le
        (fun a ↦ by split <;> simp [s.fullSpectralWeight_nonneg])
        (fun a ↦ by split <;> simp [s.fullSpectralWeight_nonneg])
    have hComplex : (∑' a, (s.fullSpectralWeight a : ℂ) *
        ⟪(A.repr ∘ s.fullSpectralVector) a,
          exchangeOccupationProjector i ((A.repr ∘ s.fullSpectralVector) a)⟫_ℂ) =
        ((∑' a, if inc a = i then s.fullSpectralWeight a else 0 : ℝ) : ℂ) := by
      have hCast := Complex.ofRealCLM.map_tsum hs
      change ((∑' a, if inc a = i then s.fullSpectralWeight a else 0 : ℝ) : ℂ) =
        ∑' a, ((if inc a = i then s.fullSpectralWeight a else 0 : ℝ) : ℂ) at hCast
      rw [hCast]
      apply tsum_congr
      intro a
      simp only [Function.comp_apply, ← hInc a, inner_exchangeOccupationProjector,
        HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp A.orthonormal i (inc a)]
      by_cases h : inc a = i
      · simp only [h, ite_true, norm_one, one_pow, Complex.ofReal_one, mul_one]
      · simp only [h, Ne.symm h, ite_false, norm_zero, zero_pow (by decide : 2 ≠ 0),
          Complex.ofReal_zero, mul_zero]
    rw [hComplex, Complex.ofReal_re]
  have hOn (a : s.FullSpectralIndex) : q (inc a) = s.fullSpectralWeight a := by
    rw [hq, tsum_eq_single a, ite_eq_left rfl]
    intro b hb
    exact ite_eq_right (fun h ↦ hb (inc.injective h))
  have hOff (i : I) (hi : i ∉ Set.range inc) : q i = 0 := by
    rw [hq]
    simp only [show ∀ a, inc a ≠ i from fun a h ↦ hi ⟨a, h⟩, ite_false, tsum_zero]
  refine (inc.injective.hasSum_iff (f := fun i ↦ Real.negMulLog (q i)) (fun i hi ↦ ?_)).mp ?_
  · simp [hOff i hi]
  · exact (FockSpectralTrial.fullSpectralShannon_hasSum s T hE).congr_fun (fun a ↦ by
      change Real.negMulLog (q (inc a)) = Real.negMulLog (s.fullSpectralWeight a)
      rw [hOn])

/-- Spectral realization of an output partial trace. The completion of the
output basis permits zero-weight directions, including empty sectors. -/
structure ExchangeFillingMarginal {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (B : HilbertBasis Ω ℂ H) (ψ : K → H)
    (p : K → ℝ) (e : I × J ≃ Ω) where
  basis : HilbertBasis I ℂ (PeriodicBosonicFock L)
  index : s.FullSpectralIndex ↪ I
  basis_apply : ∀ a, basis (index a) = s.fullSpectralVector a
  partialTrace_eq : exchangeFillingReducedExpectation B ψ p e =
    mixedLocalExpectation s.fullSpectralWeight (basis.repr ∘ s.fullSpectralVector)

/-- The full spectral vectors of a physical Fock trial extend to a
Hilbert basis, even when the density operator has a kernel. -/
theorem FockSpectralTrial.exists_fullSpectralBasis {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) :
    ∃ (W : Set (PeriodicBosonicFock L)) (A : HilbertBasis W ℂ (PeriodicBosonicFock L))
      (inc : s.FullSpectralIndex ↪ W), ∀ a, A (inc a) = s.fullSpectralVector a := by
  have h := s.orthonormal_fullSpectralVector
  obtain ⟨W, A, hW, hA⟩ := h.toSubtypeRange.exists_hilbertBasis_extension
  let inc : s.FullSpectralIndex ↪ W :=
    ⟨fun a ↦ ⟨s.fullSpectralVector a, hW ⟨a, rfl⟩⟩,
      fun _ _ hEq ↦ h.linearIndependent.injective (congrArg Subtype.val hEq)⟩
  exact ⟨W, A, inc, fun a ↦ congrFun hA (inc a)⟩

/-- The coordinate expression of the full spectral expectation is the
pushforward of the same physical expectation by the chosen basis. -/
theorem FockSpectralTrial.lift_fullSpectralExpectation {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (A : HilbertBasis I ℂ (PeriodicBosonicFock L)) :
    liftLocalExpectation A.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
        (mixedLocalExpectation s.fullSpectralWeight s.fullSpectralVector) =
      mixedLocalExpectation s.fullSpectralWeight (A.repr ∘ s.fullSpectralVector) := by
  unfold mixedLocalExpectation
  rw [(liftLocalExpectation A.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).map_tsum
    (mixedLocalExpectation_summable _ _ s.fullSpectralWeight_nonneg s.fullSpectralWeight_hasSum.summable
      (fun a ↦ (s.orthonormal_fullSpectralVector.norm_eq_one a).le))]
  simp only [map_smul, liftLocalExpectation_vector, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply]

/-- The output's spectral realization determines the entropy of the
actual partial trace, including its number-sector weights. -/
theorem ExchangeFillingMarginal.entropy_hasSum {L : SideLength} {v : Interaction}
    {s : FockSpectralTrial L v} {B : HilbertBasis Ω ℂ H} {ψ : K → H}
    {p : K → ℝ} {e : I × J ≃ Ω} (M : ExchangeFillingMarginal s B ψ p e)
    (T : Temperature) (hE : Summable s.weightedSectorEnergy) :
    HasSum (fun i ↦ Real.negMulLog (localExchangeMarginalWeight B ψ p e i)) s.entropy :=
  hasSum_exchangeFillingMarginalEntropy s T hE B ψ p e M.basis M.index M.basis_apply M.partialTrace_eq

/-- The input entropy is bounded by the sum of the spectral entropies
of its physical, retained and discarded partial traces. -/
theorem exchangeFillingEntropy_le {D : Type*}
    {L₁ L₂ Lph Laux Ldisc : SideLength} {v₁ v₂ vph vaux vdisc : Interaction}
    (input : FockSpectralTrial L₁ v₁) (aux : FockSpectralTrial L₂ v₂)
    (physical : FockSpectralTrial Lph vph) (retained : FockSpectralTrial Laux vaux)
    (discarded : FockSpectralTrial Ldisc vdisc) (T : Temperature)
    (B : HilbertBasis (I × (J × D)) ℂ H)
    (ψ : input.FullSpectralIndex × aux.FullSpectralIndex → H) (hψ : Orthonormal ℂ ψ)
    (hInput : Summable input.weightedSectorEnergy) (hAux : Summable aux.weightedSectorEnergy)
    (hPhysical : Summable physical.weightedSectorEnergy)
    (hRetained : Summable retained.weightedSectorEnergy)
    (hDiscarded : Summable discarded.weightedSectorEnergy) :
    let p : input.FullSpectralIndex × aux.FullSpectralIndex → ℝ :=
      fun a ↦ input.fullSpectralWeight a.1 * aux.fullSpectralWeight a.2
    ExchangeFillingMarginal physical B ψ p (Equiv.refl _) →
    ExchangeFillingMarginal retained B ψ p (localExchangeAuxTraceIndex I J D) →
    ExchangeFillingMarginal discarded B ψ p (localExchangeDiscardTraceIndex I J D) →
    input.entropy + aux.entropy ≤ physical.entropy + retained.entropy + discarded.entropy := by
  intro p Q R S
  have hIn := FockSpectralTrial.fullSpectralShannon_hasSum input T hInput
  have hAu := FockSpectralTrial.fullSpectralShannon_hasSum aux T hAux
  have hProd := localExchangeInputEntropy_hasSum input.fullSpectralWeight_nonneg
    aux.fullSpectralWeight_nonneg input.fullSpectralWeight_hasSum aux.fullSpectralWeight_hasSum
    hIn.summable hAu.summable
  have hp (a : input.FullSpectralIndex × aux.FullSpectralIndex) : 0 ≤ p a :=
    mul_nonneg (input.fullSpectralWeight_nonneg a.1) (aux.fullSpectralWeight_nonneg a.2)
  have hP : HasSum p 1 := localExchangeInputWeight_hasSum input.fullSpectralWeight_nonneg
    aux.fullSpectralWeight_nonneg input.fullSpectralWeight_hasSum aux.fullSpectralWeight_hasSum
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
  rw [hProd.tsum_eq, hIn.tsum_eq, hAu.tsum_eq, hEqQ.tsum_eq, hEqR.tsum_eq, hEqS.tsum_eq] at h
  exact h

private theorem exchangeFillingRescaledFreeEnergy_eq {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β) :
    s.rescaledFreeEnergy hβ = rescaledKineticCoefficient *
      ((∑' n, s.weightedSectorEnergy n) - (β * rescaledKineticCoefficient)⁻¹ * s.entropy) := rfl

/-- The displayed free-energy balance follows from the marginal entropy
inequality and the total-energy estimate of screening and rotation. -/
theorem exchangeFillingRescaledFreeEnergy_le
    {L₁ L₂ Lph Laux Ldisc : SideLength} {v₁ v₂ vph vaux vdisc : Interaction}
    (input : FockSpectralTrial L₁ v₁) (aux : FockSpectralTrial L₂ v₂)
    (physical : FockSpectralTrial Lph vph) (retained : FockSpectralTrial Laux vaux)
    (discarded : FockSpectralTrial Ldisc vdisc) {β cost saved : ℝ} (hβ : 0 < β)
    (hEntropy : input.entropy + aux.entropy ≤ physical.entropy + retained.entropy + discarded.entropy)
    (hEnergy : rescaledKineticCoefficient * ((∑' n, physical.weightedSectorEnergy n) +
      (∑' n, retained.weightedSectorEnergy n) + (∑' n, discarded.weightedSectorEnergy n)) + saved ≤
      rescaledKineticCoefficient * ((∑' n, input.weightedSectorEnergy n) +
        (∑' n, aux.weightedSectorEnergy n)) + cost) :
    physical.rescaledFreeEnergy hβ + retained.rescaledFreeEnergy hβ + discarded.rescaledFreeEnergy hβ + saved ≤
      input.rescaledFreeEnergy hβ + aux.rescaledFreeEnergy hβ + cost := by
  simp only [exchangeFillingRescaledFreeEnergy_eq]
  have hTemp : 0 ≤ rescaledKineticCoefficient * (β * rescaledKineticCoefficient)⁻¹ :=
    mul_nonneg rescaledKineticCoefficient_pos.le (inv_nonneg.mpr (mul_pos hβ rescaledKineticCoefficient_pos).le)
  nlinarith only [hEnergy, mul_le_mul_of_nonneg_left hEntropy hTemp]

/-- The free-energy balance for the three exchange partial traces.
The output energy estimate can include the interaction saved by screening
or by transferring particles off the physical plateau. -/
theorem exchangeFillingPartialTrace_freeEnergy_le {D : Type*}
    {L₁ L₂ Lph Laux Ldisc : SideLength} {v₁ v₂ vph vaux vdisc : Interaction}
    (input : FockSpectralTrial L₁ v₁) (aux : FockSpectralTrial L₂ v₂)
    (physical : FockSpectralTrial Lph vph) (retained : FockSpectralTrial Laux vaux)
    (discarded : FockSpectralTrial Ldisc vdisc) {β cost saved : ℝ} (hβ : 0 < β)
    (B : HilbertBasis (I × (J × D)) ℂ H)
    (ψ : input.FullSpectralIndex × aux.FullSpectralIndex → H) (hψ : Orthonormal ℂ ψ)
    (hInput : Summable input.weightedSectorEnergy) (hAux : Summable aux.weightedSectorEnergy)
    (hPhysical : Summable physical.weightedSectorEnergy)
    (hRetained : Summable retained.weightedSectorEnergy)
    (hDiscarded : Summable discarded.weightedSectorEnergy)
    (hEnergy : rescaledKineticCoefficient * ((∑' n, physical.weightedSectorEnergy n) +
      (∑' n, retained.weightedSectorEnergy n) + (∑' n, discarded.weightedSectorEnergy n)) + saved ≤
      rescaledKineticCoefficient * ((∑' n, input.weightedSectorEnergy n) +
        (∑' n, aux.weightedSectorEnergy n)) + cost) :
    let p : input.FullSpectralIndex × aux.FullSpectralIndex → ℝ :=
      fun a ↦ input.fullSpectralWeight a.1 * aux.fullSpectralWeight a.2
    ExchangeFillingMarginal physical B ψ p (Equiv.refl _) →
    ExchangeFillingMarginal retained B ψ p (localExchangeAuxTraceIndex I J D) →
    ExchangeFillingMarginal discarded B ψ p (localExchangeDiscardTraceIndex I J D) →
    physical.rescaledFreeEnergy hβ + retained.rescaledFreeEnergy hβ + discarded.rescaledFreeEnergy hβ + saved ≤
      input.rescaledFreeEnergy hβ + aux.rescaledFreeEnergy hβ + cost := by
  intro p Q R S
  let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
    inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  exact exchangeFillingRescaledFreeEnergy_le input aux physical retained discarded hβ
    (exchangeFillingEntropy_le input aux physical retained discarded T B ψ hψ
      hInput hAux hPhysical hRetained hDiscarded Q R S) hEnergy

end
end BoseEinstein
