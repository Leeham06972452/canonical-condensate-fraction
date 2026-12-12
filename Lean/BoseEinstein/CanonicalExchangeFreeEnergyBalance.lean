import BoseEinstein.LocalExchangeEntropySupport
import BoseEinstein.LocalParticleExchangeEstimates
import BoseEinstein.FockSelectedHusimiEntropy
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy

/-!
# Free-energy costs of local particle exchange

The physical output is estimated by its canonical sector supporting line.
The discarded output is estimated by the massive ideal reference. Subtracting
the supporting-line slope times the conserved particle number then leaves
only the quadratic error and the logarithmic number entropy on the physical
side.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

/-- The number law of a finite-mean Fock state has a finite first absolute
moment around every center. -/
theorem FockSpectralTrial.summable_numberWeight_mul_abs_sub {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (x : ℝ) :
    Summable (fun n ↦ s.numberWeight n * |(n : ℝ) - x|) := by
  refine (s.number_summable.add (s.numberWeight_sum.summable.mul_right |x|)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (s.numberWeight_nonneg n) (abs_nonneg _)) (fun n ↦ ?_)
  have h := mul_le_mul_of_nonneg_left (abs_sub_le ((n : ℝ)) 0 x) (s.numberWeight_nonneg n)
  simpa only [sub_zero, zero_sub, abs_neg, Nat.abs_cast, mul_add] using h

/-- Changing the center of the absolute number deviation costs at most the
distance between the two centers. -/
theorem FockSpectralTrial.numberDeviation_le {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (x y : ℝ) :
    (∑' n, s.numberWeight n * |(n : ℝ) - y|) ≤
      (∑' n, s.numberWeight n * |(n : ℝ) - x|) + |x - y| := by
  have h := (s.summable_numberWeight_mul_abs_sub y).tsum_le_tsum
    (g := fun n ↦ s.numberWeight n * |(n : ℝ) - x| + s.numberWeight n * |x - y|)
    (fun n ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (s.numberWeight_nonneg n))
    ((s.summable_numberWeight_mul_abs_sub x).add (s.numberWeight_sum.summable.mul_right |x - y|))
  rwa [(s.summable_numberWeight_mul_abs_sub x).tsum_add (s.numberWeight_sum.summable.mul_right |x - y|),
    tsum_mul_right, s.numberWeight_sum.tsum_eq, one_mul] at h

/-- The absolute deviation of the mean is bounded by the mean absolute
deviation of the output number. -/
theorem FockSpectralTrial.abs_meanParticles_sub_le_numberDeviation {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (x : ℝ) :
    |s.meanParticles - x| ≤ ∑' n, s.numberWeight n * |(n : ℝ) - x| := by
  have hSum : HasSum (fun n ↦ s.numberWeight n * ((n : ℝ) - x)) (s.meanParticles - x) := by
    simpa only [FockSpectralTrial.meanParticles, mul_sub, one_mul] using
      s.number_summable.hasSum.sub (s.numberWeight_sum.mul_right x)
  have hNorm : Summable (fun n ↦ ‖s.numberWeight n * ((n : ℝ) - x)‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.numberWeight_nonneg _)] using
      s.summable_numberWeight_mul_abs_sub x
  rw [← hSum.tsum_eq]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.numberWeight_nonneg _)] using
    norm_tsum_le_tsum_norm hNorm

/-- The rescaled free energy of the physical output is bounded below by the
canonical supporting line and the entropy of its number labels. The number
deviation is bounded by the supplied local input count. -/
theorem FockSpectralTrial.exchangeRescaledSupportingLine_le {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (j : ℕ) {β base slope error N localCount : ℝ}
    (hβ : 0 < β) (hj : (j : ℝ) ≤ N) (hError : 0 ≤ error)
    (hEnergy : Summable s.weightedSectorEnergy)
    (hLocal : (∑' n, s.numberWeight n * |(n : ℝ) - (j : ℝ)|) ≤ localCount)
    (hSupport : ∀ n, 0 < s.numberWeight n →
      base + slope * ((n : ℝ) - N) - error * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ v
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) :
    base + slope * (s.meanParticles - N) - error * (N - j + localCount) -
      (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β ≤ s.rescaledFreeEnergy hβ := by
  let c := rescaledKineticCoefficient
  let T : Temperature := ⟨(β * c)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  let M := ∑' n, s.numberWeight n * |(n : ℝ) - (j : ℝ)|
  let M' := ∑' n, s.numberWeight n * |(n : ℝ) - N|
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hSupport' (n : ℕ) (hn : 0 < s.numberWeight n) :
      base / c + (slope / c) * ((n : ℝ) - N) - (error / c) * |(n : ℝ) - N| ≤
        canonicalFreeEnergy ⟨n, L⟩ v T := by
    calc
      _ = (base + slope * ((n : ℝ) - N) - error * |(n : ℝ) - N|) / c := by
        field_simp [hc.ne']
      _ ≤ _ := (div_le_iff₀ hc).2 ((hSupport n hn).trans_eq (mul_comm _ _))
  have hOutput := s.exchangeSupportingLine_freeEnergy_le T j hEnergy
    (s.summable_numberWeight_mul_abs_sub (j : ℝ)).hasSum
    (s.summable_numberWeight_mul_abs_sub N).hasSum hSupport'
  have hScaled := mul_le_mul_of_nonneg_left hOutput hc.le
  change c * (base / c + (slope / c) * (s.meanParticles - N) - (error / c) * M' -
    T.val * (Real.log (1 + M) + (1 + 2 * Real.log 2))) ≤ s.rescaledFreeEnergy hβ at hScaled
  have hNormalize (S : ℝ) :
      c * (base / c + (slope / c) * (s.meanParticles - N) - (error / c) * M' - T.val * S) =
        base + slope * (s.meanParticles - N) - error * M' - S / β := by
    dsimp only [T]
    field_simp [hc.ne', hβ.ne']
  rw [hNormalize] at hScaled
  have hM : 0 ≤ M := tsum_nonneg (fun n ↦ mul_nonneg (s.numberWeight_nonneg n) (abs_nonneg _))
  have hMoment : M' ≤ N - j + localCount := by
    have h := s.numberDeviation_le (j : ℝ) N
    rw [abs_of_nonpos (sub_nonpos.mpr hj)] at h
    change M' ≤ M + -((j : ℝ) - N) at h
    change M ≤ localCount at hLocal
    linarith only [h, hLocal]
  have hLog := Real.log_le_log (show 0 < 1 + M by positivity) (add_le_add_right hLocal 1)
  exact (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left hMoment hError) _)
    (div_le_div_of_nonneg_right (add_le_add_left hLog _) hβ.le)).trans hScaled

/-- The ideal variational bound for a number-diagonal spectral state at
chemical potential `-m`, with the full massive finite-volume pressure. -/
theorem FockSpectralTrial.exchangeMassiveIdeal_freeEnergy_le {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hEnergy : Summable s.weightedSectorEnergy) :
    -m * s.meanParticles - massiveIdealLogPartition L β m / β ≤ s.rescaledFreeEnergy hβ := by
  have hGap (k : Mode) : 0 < idealModeGap L β m k :=
    mul_pos hβ (add_pos_of_nonneg_of_pos
      (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
  have hAffine (k : Mode) : idealModeGap L β m k ≤
      (β * rescaledKineticCoefficient) * momentumNorm L k ^ 2 + β * m := by
    unfold idealModeGap
    exact le_of_eq (by ring)
  have hDefect := s.idealEntropyDefect_nonneg ⟨1, zero_lt_one⟩ hEnergy
    (idealModeGap L β m) hGap (summable_massiveIdealModeWeight L hβ m) hAffine
  have hMassive : 0 ≤ s.massiveReferenceDefect β m := div_nonneg hDefect hβ.le
  have hEnergyAbove := s.rescaledEnergyAboveKinetic_nonneg hEnergy
  have hIdentity := s.massiveReferenceDefect_add_energyAboveKinetic (m := m) hβ hEnergy
  linarith only [hIdentity, hMassive, hEnergyAbove]

/-- At fugacity at most one half the finite-torus ideal pressure has an
exponential envelope. The inverse-volume term retains the zero mode. -/
theorem exchangeMassiveIdeal_pressure_le (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hFugacity : Real.exp (-(β * m)) ≤ 1 / 2) :
    (massiveIdealLogPartition L β m / L.val ^ 3) / β ≤
      2 * Real.exp (-(β * m)) * (β ^ (-(3 / 2 : ℝ)) + 52 / L.val ^ 3) / β := by
  let q := Real.exp (-(β * m))
  let C := β ^ (-(3 / 2 : ℝ)) + 52 / L.val ^ 3
  let w (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := hFugacity.trans_lt (by norm_num)
  have hC : 0 ≤ C := add_nonneg (Real.rpow_nonneg hβ.le _)
    (div_nonneg (by norm_num) (pow_nonneg L.property.le _))
  have hw₀ (n : ℕ) : 0 ≤ w n := by dsimp only [w]; positivity
  have hw₁ (n : ℕ) : w n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hSeries := summable_weighted_rescaledHeatSeries L hβ hm w hw₀ hw₁
  have hGeom := (hasSum_geometric_of_lt_one hq hq₁).mul_left (q * C)
  have hSum := hSeries.tsum_le_tsum (g := fun n ↦ (q * C) * q ^ n) (fun n ↦ by
    have ht := rescaledCycleTime_pos hβ n
    have hBase : β ≤ rescaledCycleTime β n := by
      simpa only [rescaledCycleTime, one_mul] using mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (Nat.cast_nonneg n) : (1 : ℝ) ≤ (n : ℝ) + 1) hβ.le
    have hTrace : rescaledHeatTraceDensity L (rescaledCycleTime β n) ≤ C := by
      have hCorr := rescaledHeatTraceDensity_sub_le_inv_volume L ht
      have hPow := Real.rpow_le_rpow_of_nonpos hβ hBase (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
      dsimp only [C]
      linarith only [hCorr, hPow]
    calc
      _ ≤ w n * massiveCycleWeight β m n * C :=
        mul_le_mul_of_nonneg_left hTrace (mul_nonneg (hw₀ n) (Real.exp_nonneg _))
      _ ≤ massiveCycleWeight β m n * C := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (Real.exp_nonneg _) (hw₁ n)) hC
      _ = _ := by rw [massiveCycleWeight_eq_pow, pow_succ']; ring) hGeom.summable
  rw [hGeom.tsum_eq] at hSum
  have hInv : (1 - q)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hq₁)).2
    change q ≤ 1 / 2 at hFugacity
    linarith only [hFugacity]
  rw [massiveIdealLogPartition_div_volume_eq_heatSeries L hβ hm]
  apply div_le_div_of_nonneg_right _ hβ.le
  exact hSum.trans ((mul_le_mul_of_nonneg_left hInv (mul_nonneg hq hC)).trans_eq (by ring))

/-- The total finite-volume pressure allowance for discarded particles on
the auxiliary tori at chemical potential `-u⁻¹`. -/
def exchangeDiscardPressureBound {I : Type*} (tori : Finset I) (H : I → SideLength) (β u : ℝ) : ℝ :=
  2 * Real.exp (-(β * u⁻¹)) / β *
    (β ^ (-(3 / 2 : ℝ)) * (∑ i ∈ tori, (H i).val ^ 3) + 52 * (tori.card : ℝ))

/-- The finite family of discarded marginals costs at most its count times
`u⁻¹`, plus the explicit pressure allowance. -/
theorem exchangeDiscarded_freeEnergy_le {I : Type*} (tori : Finset I)
    (H : I → SideLength) (v : I → Interaction) (discarded : ∀ i, FockSpectralTrial (H i) (v i))
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hFugacity : Real.exp (-(β * u⁻¹)) ≤ 1 / 2)
    (hEnergy : ∀ i ∈ tori, Summable (discarded i).weightedSectorEnergy) :
    -u⁻¹ * (∑ i ∈ tori, (discarded i).meanParticles) - exchangeDiscardPressureBound tori H β u ≤
      ∑ i ∈ tori, (discarded i).rescaledFreeEnergy hβ := by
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
        (discarded i).rescaledFreeEnergy hβ :=
    (sub_le_sub_left (hPressure i) _).trans
      ((discarded i).exchangeMassiveIdeal_freeEnergy_le hβ hMass (hEnergy i hi))
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_comm (tori.card : ℝ) 52, exchangeDiscardPressureBound] using
    (Finset.sum_le_sum hPoint)

/-- Subtract the canonical supporting-line slope times the exactly conserved
total number. The centered auxiliary free-energy increment is bounded by
the input excess, the local physical number costs, and the discarded species
and exchange costs. -/
theorem FockSpectralTrial.exchangeCenteredAuxiliaryFreeEnergy_le {L : SideLength} {v : Interaction}
    (physical : FockSpectralTrial L v) (j : ℕ)
    {β u F N slope μ Fin Ain Aout Fdiscard Nin Nout Ndiscard E localCount pressure cost saved : ℝ}
    (hβ : 0 < β) (hj : (j : ℝ) ≤ N) (hμ : slope + u ^ 2 ≤ μ)
    (hEnergy : Summable physical.weightedSectorEnergy)
    (hLocal : (∑' n, physical.numberWeight n * |(n : ℝ) - (j : ℝ)|) ≤ localCount)
    (hSupport : ∀ n, 0 < physical.numberWeight n →
      F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ v
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩)
    (hExcess : Fin - F + μ * (N - j) ≤ E)
    (hNumber : physical.meanParticles + Nout + Ndiscard = j + Nin)
    (hBalance : physical.rescaledFreeEnergy hβ + Aout + Fdiscard + saved ≤ Fin + Ain + cost)
    (hDiscard : -u⁻¹ * Ndiscard - pressure ≤ Fdiscard) :
    (Aout - slope * Nout) - (Ain - slope * Nin) + saved ≤
      E + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β + cost +
        (u⁻¹ + slope) * Ndiscard + pressure := by
  have hPhysical := physical.exchangeRescaledSupportingLine_le j hβ hj (sq_nonneg u) hEnergy hLocal hSupport
  have hMean := (physical.abs_meanParticles_sub_le_numberDeviation (j : ℝ)).trans hLocal
  have h := exchange_auxiliary_free_energy_le (a := -slope) hj (sq_nonneg u) hμ hExcess
    hPhysical (le_refl (N - j + localCount)) hMean hNumber hBalance
  simp only [add_neg_cancel, abs_zero, zero_add, neg_mul, ← sub_eq_add_neg] at h
  linarith only [h, hDiscard]

/-- Exact-slope balance with the discarded cost evaluated on the auxiliary
tori. The common dilution regime `u ≤ β` ensures the fugacity bound. -/
theorem FockSpectralTrial.exchangeCenteredAuxiliaryFreeEnergy_le_with_discarded {L : SideLength}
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
      (∑ i ∈ tori, (discarded i).rescaledFreeEnergy hβ) + saved ≤ Fin + Ain + cost) :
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
    hExcess hNumber hBalance (exchangeDiscarded_freeEnergy_le tori H w discarded hβ hu hFugacity hDiscardEnergy)

end
end BoseEinstein
