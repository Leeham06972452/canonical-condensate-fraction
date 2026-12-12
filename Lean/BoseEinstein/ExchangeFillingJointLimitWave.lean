import BoseEinstein.CanonicalExchangeCoarseFill
import BoseEinstein.CanonicalExchangeFreeEnergyBalance

/-!
# Joint free-energy comparison for the exchange filling bound

The physical and auxiliary inputs are compared with the three outputs. The
physical supporting line cancels the conserved number contribution. Averaging
the auxiliary marginals and dividing by the total volume and the dilute
parameter then gives the upper bound used in the subsequence comparison.
-/

namespace BoseEinstein

open Filter Set
open scoped BigOperators Topology

noncomputable section

private theorem rescaledFreeEnergy_eq_energy_sub_entropy {L : SideLength} {v : Interaction}
    (state : FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β) :
    state.rescaledFreeEnergy hβ =
      rescaledKineticCoefficient * (∑' n, state.weightedSectorEnergy n) - state.entropy / β := by
  change rescaledKineticCoefficient * ((∑' n, state.weightedSectorEnergy n) -
    (β * rescaledKineticCoefficient)⁻¹ * state.entropy) = _
  field_simp [hβ.ne', rescaledKineticCoefficient_pos.ne']

/-- Combining the kinetic costs, the interaction bound and the entropy
comparison gives the joint free-energy bound, with the discarded species
included in the output. The auxiliary input is the same trial on each torus. -/
theorem exchangeFilling_jointFreeEnergy_le {I : Type*} {L H : SideLength}
    {v w : Interaction} {j : ℕ} (tori : Finset I) (wDiscard : I → Interaction)
    (physicalIn : SectorSpectralTrial ⟨j, L⟩ v) (physicalOut : FockSpectralTrial L v)
    (trial : FockSpectralTrial H w) (auxiliary : I → FockSpectralTrial H w)
    (discarded : ∀ i, FockSpectralTrial H (wDiscard i))
    {β kineticIn kineticOut interactionIn interactionOut screenCost rotateCost : ℝ}
    (hβ : 0 < β)
    (hInputEnergy : rescaledKineticCoefficient * (physicalIn.energy +
      (tori.card : ℝ) * (∑' n, trial.weightedSectorEnergy n)) = kineticIn + interactionIn)
    (hOutputEnergy : rescaledKineticCoefficient * ((∑' n, physicalOut.weightedSectorEnergy n) +
      (∑ i ∈ tori, ∑' n, (auxiliary i).weightedSectorEnergy n) +
      (∑ i ∈ tori, ∑' n, (discarded i).weightedSectorEnergy n)) = kineticOut + interactionOut)
    (hKinetic : kineticOut ≤ kineticIn + screenCost + rotateCost)
    (hInteraction : interactionOut ≤ interactionIn)
    (hEntropy : physicalIn.entropy + (tori.card : ℝ) * trial.entropy ≤
      physicalOut.entropy + (∑ i ∈ tori, (auxiliary i).entropy) +
        (∑ i ∈ tori, (discarded i).entropy)) :
    physicalOut.rescaledFreeEnergy hβ + (∑ i ∈ tori, (auxiliary i).rescaledFreeEnergy hβ) +
        (∑ i ∈ tori, (discarded i).rescaledFreeEnergy hβ) ≤
      (rescaledKineticCoefficient * physicalIn.energy - physicalIn.entropy / β) +
        (tori.card : ℝ) * trial.rescaledFreeEnergy hβ + (screenCost + rotateCost) := by
  have hEntropyCost := div_le_div_of_nonneg_right hEntropy hβ.le
  simp only [rescaledFreeEnergy_eq_energy_sub_entropy, Finset.sum_sub_distrib, div_eq_mul_inv,
    ← Finset.mul_sum, ← Finset.sum_mul] at ⊢ hEntropyCost
  linarith only [hInputEnergy, hOutputEnergy, hKinetic, hInteraction, hEntropyCost]

/-- The centered cost per dilute volume. The discarded number is priced
at the difference between the physical slope and its ideal chemical potential. -/
def exchangeFillingJointCost (β u volume slope excess localCount screenCost rotateCost
    discardCount discardPressure : ℝ) : ℝ :=
  (excess + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β +
    (screenCost + rotateCost) + (u⁻¹ + slope) * discardCount + discardPressure) / (u * volume)

/-- The centered, normalized free-energy difference of the averaged output
and the auxiliary input trial. Its thermal pressure is the same on both
sides. The number equality and free-energy inequality for the averaged state
can include translation and gauge averaging. -/
theorem exchangeFilling_centeredAuxiliaryDefect_le {I : Type*} {L H : SideLength}
    {v w : Interaction} {j : ℕ} (tori : Finset I) (hTori : tori.Nonempty)
    (wDiscard : I → Interaction) (physicalIn : SectorSpectralTrial ⟨j, L⟩ v)
    (physicalOut : FockSpectralTrial L v) (trial averaged : FockSpectralTrial H w)
    (auxiliary : I → FockSpectralTrial H w) (discarded : ∀ i, FockSpectralTrial H (wDiscard i))
    {β u base N slope μ excess localCount p screenCost rotateCost : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (huβ : u ≤ β) (hj : (j : ℝ) ≤ N) (hμ : slope + u ^ 2 ≤ μ)
    (hPhysicalEnergy : Summable physicalOut.weightedSectorEnergy)
    (hDiscardEnergy : ∀ i ∈ tori, Summable (discarded i).weightedSectorEnergy)
    (hLocal : (∑' n, physicalOut.numberWeight n * |(n : ℝ) - (j : ℝ)|) ≤ localCount)
    (hSupport : ∀ n, 0 < physicalOut.numberWeight n →
      base + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ v
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩)
    (hExcess : (rescaledKineticCoefficient * physicalIn.energy - physicalIn.entropy / β) -
      base + μ * (N - j) ≤ excess)
    (hNumber : physicalOut.meanParticles + (∑ i ∈ tori, (auxiliary i).meanParticles) +
      (∑ i ∈ tori, (discarded i).meanParticles) = (j : ℝ) + (tori.card : ℝ) * trial.meanParticles)
    (hJoint : physicalOut.rescaledFreeEnergy hβ + (∑ i ∈ tori, (auxiliary i).rescaledFreeEnergy hβ) +
      (∑ i ∈ tori, (discarded i).rescaledFreeEnergy hβ) ≤
        (rescaledKineticCoefficient * physicalIn.energy - physicalIn.entropy / β) +
          (tori.card : ℝ) * trial.rescaledFreeEnergy hβ + (screenCost + rotateCost))
    (hAverageEnergy : (tori.card : ℝ) * averaged.rescaledFreeEnergy hβ ≤
      ∑ i ∈ tori, (auxiliary i).rescaledFreeEnergy hβ)
    (hAverageNumber : (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles) :
    (averaged.rescaledFreeEnergy hβ / H.val ^ 3 + p) / u - (slope / u) * (averaged.meanParticles / H.val ^ 3) ≤
      (trial.rescaledFreeEnergy hβ / H.val ^ 3 + p) / u - (slope / u) * (trial.meanParticles / H.val ^ 3) +
        exchangeFillingJointCost β u ((tori.card : ℝ) * H.val ^ 3) slope excess localCount
          screenCost rotateCost (∑ i ∈ tori, (discarded i).meanParticles)
          (exchangeDiscardPressureBound tori (fun _ ↦ H) β u) := by
  have hCentered := physicalOut.exchangeCenteredAuxiliaryFreeEnergy_le_with_discarded j
    tori (fun _ ↦ H) wDiscard discarded (saved := 0) hβ hu huβ hj hμ hPhysicalEnergy hDiscardEnergy
    hLocal hSupport hExcess hNumber (by simpa only [add_zero] using hJoint)
  rw [← hAverageNumber, add_zero] at hCentered
  have hAverageCentered : (tori.card : ℝ) * (averaged.rescaledFreeEnergy hβ - slope * averaged.meanParticles) -
      (tori.card : ℝ) * (trial.rescaledFreeEnergy hβ - slope * trial.meanParticles) ≤
        excess + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β +
          (screenCost + rotateCost) + (u⁻¹ + slope) * (∑ i ∈ tori, (discarded i).meanParticles) +
          exchangeDiscardPressureBound tori (fun _ ↦ H) β u := by
    linarith only [hCentered, hAverageEnergy]
  have hCard : 0 < (tori.card : ℝ) := Nat.cast_pos.mpr hTori.card_pos
  have hVolume : 0 < u * ((tori.card : ℝ) * H.val ^ 3) := mul_pos hu (mul_pos hCard (pow_pos H.property 3))
  calc
    _ = (trial.rescaledFreeEnergy hβ / H.val ^ 3 + p) / u - (slope / u) * (trial.meanParticles / H.val ^ 3) +
        ((tori.card : ℝ) * (averaged.rescaledFreeEnergy hβ - slope * averaged.meanParticles) -
          (tori.card : ℝ) * (trial.rescaledFreeEnergy hβ - slope * trial.meanParticles)) /
          (u * ((tori.card : ℝ) * H.val ^ 3)) := by field_simp [hu.ne', H.property.ne', hCard.ne']; ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hAverageCentered hVolume.le) _

/-- The centered joint balance, a density-one auxiliary trial and a small
shell count give the filling bound. The output free energies include the
pressure shift and are measured in units of the dilute parameter. -/
theorem eventually_exchangeFilling_of_centeredAuxiliaryDefect
    {d input f trialFree trialDensity s b err trialErr shellErr : ℕ → ℝ}
    {b₀ D cost shellCost δ : ℝ}
    (hδ : 0 < δ) (hGap : ∀ᶠ n in atTop, b n + δ ≤ 1)
    (hD : ∀ᶠ n in atTop, d n ∈ Icc 0 D)
    (hb : Tendsto b atTop (𝓝 b₀)) (hs : Tendsto s atTop (𝓝 (2 * (1 + b₀))))
    (hTrialDensity : Tendsto trialDensity atTop (𝓝 1))
    (hErr : Tendsto err atTop (𝓝 0)) (hTrialErr : Tendsto trialErr atTop (𝓝 0))
    (hShellErr : Tendsto shellErr atTop (𝓝 0))
    (hShell : ∀ᶠ n in atTop, |d n - input n| ≤ shellCost + shellErr n)
    (hTrial : ∀ᶠ n in atTop, trialFree n ≤ localScatteringPolynomial (b n) 1 + trialErr n)
    (hBalance : ∀ᶠ n in atTop, f n - s n * d n ≤ trialFree n - s n * trialDensity n + cost + err n)
    (hLower : ∀ (φ : ℕ → ℕ) (d₀ : ℝ), StrictMono φ →
      Tendsto (d ∘ φ) atTop (𝓝 d₀) →
      ∀ ε > 0, ∀ᶠ n in atTop, localScatteringPolynomial b₀ d₀ - ε ≤ f (φ n))
    (hCost : cost < (δ / 4) ^ 2) (hShellCost : shellCost < δ / 4) :
    ∀ᶠ n in atTop, b n + δ / 2 ≤ input n := by
  let error (n : ℕ) := err n + trialErr n + s n * (1 - trialDensity n)
  have hError : Tendsto error atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero] using
      (hErr.add hTrialErr).add (hs.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hTrialDensity))
  have hUpper : ∀ᶠ n in atTop, f n - s n * d n ≤ localScatteringPolynomial (b n) 1 - s n + cost + error n := by
    filter_upwards [hTrial, hBalance] with n hT hB
    dsimp only [error]
    linarith only [hT, hB]
  have hClose := eventually_localExchange_auxiliaryDensity_close hD hb hs hError hUpper hLower
    (by positivity) hCost
  have hSmallShell : ∀ᶠ n in atTop, shellCost + shellErr n < δ / 4 :=
    (tendsto_const_nhds.add hShellErr).eventually_lt_const (by simpa only [add_zero] using hShellCost)
  filter_upwards [hGap, hShell, hClose, hSmallShell] with n hG hS hCl hSmall
  linarith only [hG, (abs_lt.mp hCl).1, (abs_le.mp hS).2, hSmall]

/-- A sequence in the condensed regime has a convergent thermal-density
subsequence along any proposed failures. The local equilibrium lower bound
only needs to apply when the output density also converges and its scaled
free energy is bounded above. -/
theorem eventually_exchangeFilling_of_boundedThermalDensity
    {d input f trialFree trialDensity s b err trialErr shellErr : ℕ → ℝ}
    {D cost shellCost δ : ℝ}
    (hδ : 0 < δ) (hb₀ : ∀ᶠ n in atTop, 0 ≤ b n) (hGap : ∀ᶠ n in atTop, b n + δ ≤ 1)
    (hD : ∀ᶠ n in atTop, d n ∈ Icc 0 D)
    (hSlope : Tendsto (fun n ↦ s n - 2 * (1 + b n)) atTop (𝓝 0))
    (hTrialDensity : Tendsto trialDensity atTop (𝓝 1))
    (hErr : Tendsto err atTop (𝓝 0)) (hTrialErr : Tendsto trialErr atTop (𝓝 0))
    (hShellErr : Tendsto shellErr atTop (𝓝 0))
    (hShell : ∀ᶠ n in atTop, |d n - input n| ≤ shellCost + shellErr n)
    (hTrial : ∀ᶠ n in atTop, trialFree n ≤ localScatteringPolynomial (b n) 1 + trialErr n)
    (hBalance : ∀ᶠ n in atTop, f n - s n * d n ≤ trialFree n - s n * trialDensity n + cost + err n)
    (hLower : ∀ (φ : ℕ → ℕ) (b₀ d₀ : ℝ), StrictMono φ →
      Tendsto (b ∘ φ) atTop (𝓝 b₀) → Tendsto (d ∘ φ) atTop (𝓝 d₀) →
      (∃ C : ℝ, ∀ᶠ n in atTop, f (φ n) ≤ C) →
      ∀ ε > 0, ∀ᶠ n in atTop, localScatteringPolynomial b₀ d₀ - ε ≤ f (φ n))
    (hCost : cost < (δ / 4) ^ 2) (hShellCost : shellCost < δ / 4) :
    ∀ᶠ n in atTop, b n + δ / 2 ≤ input n := by
  by_contra hFill
  have hRange : ∀ᶠ n in atTop, b n ∈ Icc 0 (1 - δ) := by
    filter_upwards [hb₀, hGap] with n hNonneg hGap'
    exact ⟨hNonneg, by linarith only [hGap']⟩
  obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop ((not_eventually.1 hFill).and_eventually hRange)
  obtain ⟨b₀, _, ψ, hψ, hbψ⟩ := isCompact_Icc.tendsto_subseq (x := b ∘ φ) (fun n ↦ (hBad n).2)
  let index := φ ∘ ψ
  have hIndex : StrictMono index := hφ.comp hψ
  have hThermal : Tendsto (b ∘ index) atTop (𝓝 b₀) := hbψ
  have hSl : Tendsto (s ∘ index) atTop (𝓝 (2 * (1 + b₀))) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hSlope.comp hIndex.tendsto_atTop).add ((hThermal.const_add 1).const_mul 2)
  have hLowerIndex (θ : ℕ → ℕ) (d₀ : ℝ) (hθ : StrictMono θ)
      (hd₀ : Tendsto ((d ∘ index) ∘ θ) atTop (𝓝 d₀)) :
      ∀ ε > 0, ∀ᶠ n in atTop, localScatteringPolynomial b₀ d₀ - ε ≤ (f ∘ index) (θ n) := by
    let subsequence := index ∘ θ
    have hSubsequence : StrictMono subsequence := hIndex.comp hθ
    have ht := hSubsequence.tendsto_atTop
    have hPoly : Tendsto (fun n ↦ localScatteringPolynomial (b (subsequence n)) 1) atTop
        (𝓝 (localScatteringPolynomial b₀ 1)) := by
      unfold localScatteringPolynomial
      exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hThermal.comp hθ.tendsto_atTop)).pow 2)
    have hBound := (((hPoly.add (hTrialErr.comp ht)).add
      ((hSl.comp hθ.tendsto_atTop).mul (hd₀.sub (hTrialDensity.comp ht)))).add_const cost).add (hErr.comp ht)
    apply hLower subsequence b₀ d₀ hSubsequence (hThermal.comp hθ.tendsto_atTop) hd₀
    refine ⟨localScatteringPolynomial b₀ 1 + 0 + 2 * (1 + b₀) * (d₀ - 1) + cost + 0 + 1, ?_⟩
    have hLT := hBound.eventually_lt_const (lt_add_one _)
    filter_upwards [hLT, ht.eventually hTrial, ht.eventually hBalance] with n hL hT hB
    dsimp only [subsequence, Function.comp_apply] at hL hT hB ⊢
    linarith only [hL, hT, hB]
  have hFillIndex := eventually_exchangeFilling_of_centeredAuxiliaryDefect hδ
    (hIndex.tendsto_atTop.eventually hGap) (hIndex.tendsto_atTop.eventually hD) hThermal hSl
    (hTrialDensity.comp hIndex.tendsto_atTop) (hErr.comp hIndex.tendsto_atTop)
    (hTrialErr.comp hIndex.tendsto_atTop) (hShellErr.comp hIndex.tendsto_atTop)
    (hIndex.tendsto_atTop.eventually hShell) (hIndex.tendsto_atTop.eventually hTrial)
    (hIndex.tendsto_atTop.eventually hBalance) hLowerIndex hCost hShellCost
  obtain ⟨n, hn⟩ := hFillIndex.exists
  exact (hBad (ψ n)).1 hn

end
end BoseEinstein
