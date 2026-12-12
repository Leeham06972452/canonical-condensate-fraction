import BoseEinstein.ExchangeCoarseHardSphereComparisonDefect

/-! The auxiliary and discarded arms use their actual kinetic free energies. -/
namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped Classical

noncomputable section

/-- The finite family of discarded marginals costs at most its count times
`u⁻¹`, plus the explicit pressure allowance. -/
theorem exchangeDiscarded_idealFreeEnergy_le {I : Type*} (tori : Finset I)
    (H : I → SideLength) (v : I → Interaction) (discarded : ∀ i, FockSpectralTrial (H i) (v i))
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hFugacity : Real.exp (-(β * u⁻¹)) ≤ 1 / 2)
    (hEnergy : ∀ i ∈ tori, Summable (discarded i).weightedSectorEnergy) :
    -u⁻¹ * (∑ i ∈ tori, (discarded i).meanParticles) - exchangeDiscardPressureBound tori H β u ≤
      ∑ i ∈ tori, ((discarded i).rescaledFreeEnergy hβ - (discarded i).rescaledEnergyAboveKinetic) := by
  have hMass : 0 < u⁻¹ := inv_pos.mpr hu
  have hPressure (i : I) : massiveIdealLogPartition (H i) β u⁻¹ / β ≤
      (2 * Real.exp (-(β * u⁻¹)) / β) * (β ^ (-(3 / 2 : ℝ)) * (H i).val ^ 3 + 52) := by
    have hVol : 0 < (H i).val ^ 3 := pow_pos (H i).property _
    have h := mul_le_mul_of_nonneg_right
      (exchangeMassiveIdeal_pressure_le (H i) hβ hMass hFugacity) hVol.le
    calc
      _ = ((massiveIdealLogPartition (H i) β u⁻¹ / (H i).val ^ 3) / β) * (H i).val ^ 3 := by
        field_simp [(H i).property.ne', hβ.ne']
      _ ≤ _ := h
      _ = _ := by field_simp [(H i).property.ne', hβ.ne']
  have hPoint (i : I) (hi : i ∈ tori) :
      -u⁻¹ * (discarded i).meanParticles -
        (2 * Real.exp (-(β * u⁻¹)) / β) * (β ^ (-(3 / 2 : ℝ)) * (H i).val ^ 3 + 52) ≤
        ((discarded i).rescaledFreeEnergy hβ - (discarded i).rescaledEnergyAboveKinetic) :=
    (sub_le_sub_left (hPressure i) _).trans
      (by
        have hD := (discarded i).massiveReferenceDefect_nonneg hβ hMass (hEnergy i hi)
        have hI := (discarded i).massiveReferenceDefect_add_energyAboveKinetic hβ (hEnergy i hi) (m := u⁻¹)
        linarith only [hD, hI])
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_comm (tori.card : ℝ) 52, exchangeDiscardPressureBound] using
    (Finset.sum_le_sum hPoint)

/-- Exact-slope balance with the discarded cost evaluated on the auxiliary
tori. The common dilution regime `u ≤ β` ensures the fugacity bound. -/
theorem FockSpectralTrial.exchangeCenteredAuxiliaryFreeEnergy_le_with_idealDiscarded {L : SideLength}
    {v : Interaction} (physical : FockSpectralTrial L v) (j : ℕ)
    {I : Type*} (tori : Finset I) (H : I → SideLength) (w : I → Interaction)
    (discarded : ∀ i, FockSpectralTrial (H i) (w i))
    {β u F N slope μ Fin Ain Aout Nin Nout E localCount cost saved : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (huβ : u ≤ β) (hj : (j : ℝ) ≤ N) (hμ : slope + u ^ 2 ≤ μ)
    (hEnergy : Summable physical.weightedSectorEnergy)
    (hDiscardEnergy : ∀ i ∈ tori, Summable (discarded i).weightedSectorEnergy)
    (hLocal : (∑' n, physical.numberWeight n * |(n : ℝ) - (j : ℝ)|) ≤ localCount)
    (hSupport : ∀ n, 0 < physical.numberWeight n →
      F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ v
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩)
    (hExcess : Fin - F + μ * (N - j) ≤ E)
    (hNumber : physical.meanParticles + Nout + (∑ i ∈ tori, (discarded i).meanParticles) = j + Nin)
    (hBalance : physical.rescaledFreeEnergy hβ + Aout +
      (∑ i ∈ tori, ((discarded i).rescaledFreeEnergy hβ - (discarded i).rescaledEnergyAboveKinetic)) + saved ≤ Fin + Ain + cost) :
    (Aout - slope * Nout) - (Ain - slope * Nin) + saved ≤
      E + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β + cost +
        (u⁻¹ + slope) * (∑ i ∈ tori, (discarded i).meanParticles) + exchangeDiscardPressureBound tori H β u := by
  have hFugacity : Real.exp (-(β * u⁻¹)) ≤ 1 / 2 := by
    have hRatio : 1 ≤ β * u⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div hu).2 huβ
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by
      linarith only [hRatio, Real.add_one_le_exp (β * u⁻¹)])
  exact physical.exchangeCenteredAuxiliaryFreeEnergy_le j hβ hj hμ hEnergy hLocal hSupport
    hExcess hNumber hBalance (exchangeDiscarded_idealFreeEnergy_le tori H w discarded hβ hu hFugacity hDiscardEnergy)


/-- With the auxiliary output evaluated by its ideal massive energy, the
centered joint exchange bound pays for the actual reference defects and
the physical pair-energy saving. -/
theorem FockSpectralTrial.exchangeCoarse_massiveDefect_add_saved_le_idealDiscarded
    {I : Type*} {L H : SideLength} {v w : Interaction} (physicalOut : FockSpectralTrial L v)
    (j : ℕ) (cells : Finset I) (auxiliary : I → FockSpectralTrial H w)
    (wDiscard : I → Interaction) (discarded : ∀ i, FockSpectralTrial H (wDiscard i))
    {β u F N slope μ Fin Ain Nin E localCount cost saved : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (huβ : u ≤ β) (hj : (j : ℝ) ≤ N) (hμ : slope + u ^ 2 ≤ μ)
    (hPhysical : Summable physicalOut.weightedSectorEnergy)
    (hAux : ∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy)
    (hDiscard : ∀ i ∈ cells, Summable (discarded i).weightedSectorEnergy)
    (hLocal : (∑' n, physicalOut.numberWeight n * |(n : ℝ) - j|) ≤ localCount)
    (hSupport : ∀ n, 0 < physicalOut.numberWeight n →
      F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ v
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩)
    (hExcess : Fin - F + μ * (N - j) ≤ E)
    (hInputIdeal : Ain + u * Nin = -(cells.card : ℝ) * (massiveIdealLogPartition H β u / β))
    (hNumber : physicalOut.meanParticles + (∑ i ∈ cells, (auxiliary i).meanParticles) +
      (∑ i ∈ cells, (discarded i).meanParticles) = j + Nin)
    (hBalance : physicalOut.rescaledFreeEnergy hβ +
      (∑ i ∈ cells, ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic)) +
      (∑ i ∈ cells, ((discarded i).rescaledFreeEnergy hβ - (discarded i).rescaledEnergyAboveKinetic)) + saved ≤ Fin + Ain + cost) :
    (∑ i ∈ cells, (auxiliary i).massiveReferenceDefect β u) + saved ≤
      E + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β + cost +
        (u⁻¹ + slope) * (∑ i ∈ cells, (discarded i).meanParticles) +
        exchangeDiscardPressureBound cells (fun _ ↦ H) β u +
        (slope + u) * ((∑ i ∈ cells, (auxiliary i).meanParticles) - Nin) := by
  have hCentered := physicalOut.exchangeCenteredAuxiliaryFreeEnergy_le_with_idealDiscarded j cells
    (fun _ ↦ H) wDiscard discarded hβ hu huβ hj hμ hPhysical hDiscard hLocal hSupport
    hExcess hNumber hBalance
  have hPoint (i : I) (hi : i ∈ cells) : (auxiliary i).massiveReferenceDefect β u =
      ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic) +
        u * (auxiliary i).meanParticles + massiveIdealLogPartition H β u / β := by
    linarith only [(auxiliary i).massiveReferenceDefect_add_energyAboveKinetic hβ (hAux i hi) (m := u)]
  have hSum := Finset.sum_congr rfl hPoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hSum
  linarith only [hCentered, hSum, hInputIdeal]

set_option maxHeartbeats 2500000 in
/-- The native exchange balance with ideal auxiliary energy pays for the sum of massive-reference
defects and comparison pair energy on the plateaus. The original canonical input excess is
converted to the rescaled energy units. -/
theorem exists_exchangeCoarseHardSphereComparisonDefect_le_of_idealDiscardedBalance
    {βstar B S : ℝ} (hβstar : 0 < βstar) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {I : Type*} {L H a : SideLength} {w : Interaction}
      (physicalOut : FockSpectralTrial L (.hardSphere a)) (j : ℕ) (cells : Finset I)
      (auxiliary : I → FockSpectralTrial H w)
      (plateauPair : I → ℝ)
      (wDiscard : I → Interaction) (discarded : ∀ i, FockSpectralTrial H (wDiscard i))
      {β u K F N slope μ Fin Ain Nin E localCount neighborhood cost saved : ℝ},
      ∀ (hβ : 0 < β), βstar ≤ β → 0 < u → u ≤ β → u ≤ 1 → 1 ≤ K → u * K ^ 3 = K →
      H.val = 24 * K → cells.Nonempty → (j : ℝ) ≤ N → slope + u ^ 2 ≤ μ → 0 ≤ E →
      Summable physicalOut.weightedSectorEnergy →
      (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) →
      (∀ i ∈ cells, Summable (discarded i).weightedSectorEnergy) →
      (∑' n, physicalOut.numberWeight n * |(n : ℝ) - j|) ≤ localCount →
      (∀ n, 0 < physicalOut.numberWeight n → F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ (.hardSphere a)
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) →
      Fin - F + μ * (N - j) ≤ rescaledKineticCoefficient * E →
      Ain + u * Nin = -(cells.card : ℝ) * (massiveIdealLogPartition H β u / β) →
      physicalOut.meanParticles + (∑ i ∈ cells, (auxiliary i).meanParticles) +
        (∑ i ∈ cells, (discarded i).meanParticles) = j + Nin →
      physicalOut.rescaledFreeEnergy hβ +
        (∑ i ∈ cells, ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic)) +
        (∑ i ∈ cells, ((discarded i).rescaledFreeEnergy hβ - (discarded i).rescaledEnergyAboveKinetic)) + saved ≤ Fin + Ain + cost →
      (∑ i ∈ cells, plateauPair i) ≤ saved →
      0 ≤ localCount → 0 ≤ neighborhood → 0 ≤ (∑ i ∈ cells, (discarded i).meanParticles) →
      |slope| ≤ S * u → localCount ≤ B * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      |(∑ i ∈ cells, (auxiliary i).meanParticles) - Nin| ≤ B * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      cost ≤ B * u * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      (∑ i ∈ cells, (discarded i).meanParticles) ≤ B * u ^ 3 * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      (∑ i ∈ cells, (plateauPair i + (auxiliary i).massiveReferenceDefect β u)) ≤
        D * (E + (cells.card : ℝ) * K + u * neighborhood) := by
  obtain ⟨D, hD, hRough⟩ := exchangeCoarse_rough_le_of_localCosts hβstar hB hS
  refine ⟨D, hD, ?_⟩
  intro I L H a w physicalOut j cells auxiliary plateauPair wDiscard discarded β u K F N slope μ Fin Ain Nin E
    localCount neighborhood cost saved hβ hβstar' hu huβ hu₁ hK hScale hH hCells hj hμ hE hEnergy hAux hDiscard
    hLocal hSupport hExcess hInput hNumber hBalance hPair hL₀ hn hDiscard₀ hSlope hLocal' hChange hCost hScreen
  have hk : rescaledKineticCoefficient ≤ 1 := by
    unfold rescaledKineticCoefficient
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hE' : Fin - F + μ * (N - j) ≤ E := hExcess.trans (mul_le_of_le_one_left hE hk)
  have h := physicalOut.exchangeCoarse_massiveDefect_add_saved_le_idealDiscarded j cells auxiliary wDiscard discarded hβ hu huβ hj hμ
    hEnergy hAux hDiscard hLocal hSupport hE' hInput hNumber hBalance
  rw [Finset.sum_add_distrib, add_comm]
  calc
    _ <= (∑ i ∈ cells, (auxiliary i).massiveReferenceDefect β u) + saved := add_le_add le_rfl hPair
    _ <= _ := h.trans (hRough cells H hCells hH hβstar' hu hu₁ hK hScale hE hL₀ hn hDiscard₀ hSlope
      hLocal' hChange hCost hScreen)


end
end BoseEinstein
