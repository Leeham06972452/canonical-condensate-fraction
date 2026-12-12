import BoseEinstein.SharpScatteringErrorAbsorptionEnergy
import BoseEinstein.RescaledIdealHealingLength

/-!
# Reference pressure and mass correction for sharp scattering
-/

namespace BoseEinstein

noncomputable section

/-- The rescaled energy in excess of the measured kinetic energy. -/
def FockSpectralTrial.rescaledEnergyAboveKinetic {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) : ℝ :=
  rescaledKineticCoefficient * ((∑' n, s.weightedSectorEnergy n) -
    ∑' k : GrandOccupation, s.modeProbability k * occupationKineticEnergy L k.2)

theorem FockSpectralTrial.rescaledEnergyAboveKinetic_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy) :
    0 ≤ s.rescaledEnergyAboveKinetic := by
  let f (k : GrandOccupation) := s.modeProbability k * occupationKineticEnergy L k.2
  have hSum : Summable f := s.modeMeanKinetic_summable hE
  have hRow₀ (n : ℕ) : 0 ≤ ∑' k : Occupation n, f ⟨n, k⟩ :=
    tsum_nonneg fun k ↦ mul_nonneg (s.modeProbability_nonneg _) (occupationKineticEnergy_nonneg L k)
  have hRow (n : ℕ) : (∑' k : Occupation n, f ⟨n, k⟩) ≤ s.weightedSectorEnergy n := by
    by_cases hn : 0 < s.numberWeight n
    · have h := (s.sector n hn).modeMeanKinetic_le_energy.2
      simp only [f, FockSpectralTrial.modeProbability, FockSpectralTrial.conditionalModeProbability,
        dite_eq_left hn, mul_assoc, tsum_mul_left, FockSpectralTrial.weightedSectorEnergy]
      exact mul_le_mul_of_nonneg_left h hn.le
    · have hz : s.numberWeight n = 0 := le_antisymm (not_lt.1 hn) (s.numberWeight_nonneg n)
      simp [f, FockSpectralTrial.modeProbability, FockSpectralTrial.weightedSectorEnergy, hz]
  apply mul_nonneg rescaledKineticCoefficient_pos.le
  apply sub_nonneg.mpr
  change (∑' k, f k) ≤ _
  rw [hSum.tsum_sigma' (fun n ↦ hSum.sigma_factor n)]
  exact (hE.of_nonneg_of_le hRow₀ hRow).tsum_le_tsum hRow hE

/-- The full interacting free energy with the same kinetic prefactor as in
the massive ideal reference. -/
def FockSpectralTrial.rescaledFreeEnergy {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β) : ℝ :=
  rescaledKineticCoefficient * s.freeEnergy
    ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩

private theorem occupationGapEnergy_idealModeGap {N : ℕ} (L : SideLength) (β m : ℝ) (n : Occupation N) :
    occupationGapEnergy (idealModeGap L β m) n.counts =
      (β * rescaledKineticCoefficient) * occupationKineticEnergy L n + (β * m) * (N : ℝ) := by
  have hN : (∑ k ∈ n.counts.support, (n.counts k : ℝ)) = (N : ℝ) := by
    exact_mod_cast (show (∑ k ∈ n.counts.support, n.counts k) = N from n.total)
  unfold occupationGapEnergy
  calc
    _ = ∑ k ∈ n.counts.support,
      ((β * rescaledKineticCoefficient) * ((n.counts k : ℝ) * momentumNorm L k ^ 2) +
        (β * m) * (n.counts k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold idealModeGap
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← occupationKineticEnergy_eq_sum, hN]

/-- Exact energy identity used when returning the ideal defect to the
interacting free energy. -/
theorem FockSpectralTrial.massiveReferenceDefect_add_energyAboveKinetic {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β m : ℝ} (hβ : 0 < β) (hE : Summable s.weightedSectorEnergy) :
    s.massiveReferenceDefect β m + s.rescaledEnergyAboveKinetic =
      s.rescaledFreeEnergy hβ + m * s.meanParticles + massiveIdealLogPartition L β m / β := by
  let c := rescaledKineticCoefficient
  let K := ∑' k : GrandOccupation, s.modeProbability k * occupationKineticEnergy L k.2
  have hSum := ((s.modeMeanKinetic_summable hE).hasSum.mul_left (β * c)).add
    (s.modeMeanParticles_hasSum.mul_left (β * m))
  have hExp : (∑' k : GrandOccupation, s.modeProbability k * occupationGapEnergy (idealModeGap L β m) k.2.counts) =
      (β * c) * K + (β * m) * s.meanParticles := by
    refine (tsum_congr (fun k ↦ ?_)).trans hSum.tsum_eq
    rw [occupationGapEnergy_idealModeGap]
    ring
  unfold FockSpectralTrial.massiveReferenceDefect FockSpectralTrial.idealEntropyDefect
  rw [hExp, ← massiveIdealLogPartition_eq_dispersion]
  change ((β * c * K + β * m * s.meanParticles) - s.entropy + massiveIdealLogPartition L β m) / β +
      c * ((∑' n, s.weightedSectorEnergy n) - K) =
    c * ((∑' n, s.weightedSectorEnergy n) - (β * c)⁻¹ * s.entropy) +
      m * s.meanParticles + massiveIdealLogPartition L β m / β
  field_simp [hβ.ne', (show c ≠ 0 from rescaledKineticCoefficient_pos.ne')]
  ring

/-- In a box at least as large as the healing length, replacing the
positive-mass pressure by the limiting ideal pressure, and removing the
mass penalty on the particles, together cost order u^(19/16) per volume. -/
theorem exists_sharpScattering_freeEnergy_pressureCorrection {β₀ D : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) (v : Interaction) (s : FockSpectralTrial L v)
      {u β : ℝ} (hβ : β₀ ≤ β), 0 < u → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      Summable s.weightedSectorEnergy → s.meanParticles / L.val ^ 3 ≤ D →
      let m := u ^ (5 / 4 : ℝ)
      |(s.massiveReferenceDefect β m + s.rescaledEnergyAboveKinetic) / L.val ^ 3 -
        (s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β)| ≤
        C * u ^ (19 / 16 : ℝ) := by
  obtain ⟨C, hC, hP⟩ := exists_massiveIdeal_healingLength_standardMass_bounds hβ₀
  refine ⟨C + D, add_pos_of_pos_of_nonneg hC hD, ?_⟩
  intro L v s u β hβ hu hu₁ hL hE hN
  let V := L.val ^ 3
  let m := u ^ (5 / 4 : ℝ)
  have hM : 0 ≤ m := Real.rpow_nonneg hu.le _
  have hN₀ : 0 ≤ s.meanParticles / V := div_nonneg
    (tsum_nonneg (fun n ↦ mul_nonneg (s.numberWeight_nonneg n) (Nat.cast_nonneg _)))
    (pow_nonneg L.property.le 3)
  have hSmall : m ≤ u ^ (19 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hMass : m * (s.meanParticles / V) ≤ D * u ^ (19 / 16 : ℝ) :=
    ((mul_le_mul_of_nonneg_left hN hM).trans (mul_le_mul_of_nonneg_right hSmall hD)).trans_eq (mul_comm _ _)
  have hP' := (hP L hu hu₁ hβ hL).1
  dsimp only
  rw [s.massiveReferenceDefect_add_energyAboveKinetic (hβ₀.trans_le hβ) hE]
  change |(s.rescaledFreeEnergy (hβ₀.trans_le hβ) + m * s.meanParticles + massiveIdealLogPartition L β m / β) / V -
    (s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V + idealContinuumLogPressure β / β)| ≤ _
  rw [show (s.rescaledFreeEnergy (hβ₀.trans_le hβ) + m * s.meanParticles + massiveIdealLogPartition L β m / β) / V -
    (s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V + idealContinuumLogPressure β / β) =
      m * (s.meanParticles / V) +
        ((massiveIdealLogPartition L β m / V) / β - idealContinuumLogPressure β / β) by ring]
  calc
    _ ≤ |m * (s.meanParticles / V)| +
        |(massiveIdealLogPartition L β m / V) / β - idealContinuumLogPressure β / β| := by
      exact abs_add_le _ _
    _ ≤ D * u ^ (19 / 16 : ℝ) + C * u ^ (19 / 16 : ℝ) :=
      add_le_add ((abs_of_nonneg (mul_nonneg hM hN₀)).trans_le hMass) hP'
    _ = _ := by ring

/-- An O(u) upper bound on the rescaled free energy above the ideal value
gives the entropy defect bound that controls the derivative moments. -/
theorem exists_sharpScattering_defect_le_volume {β₀ D F : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ B > (0 : ℝ), ∀ (L : SideLength) (v : Interaction) (s : FockSpectralTrial L v)
      {u β : ℝ} (hβ : β₀ ≤ β), 0 < u → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      Summable s.weightedSectorEnergy → s.meanParticles / L.val ^ 3 ≤ D →
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      s.massiveReferenceDefect β (u ^ (5 / 4 : ℝ)) ≤ B * u * L.val ^ 3 := by
  obtain ⟨C, hC, hCorr⟩ := exists_sharpScattering_freeEnergy_pressureCorrection hβ₀ hD
  refine ⟨F + C, add_pos_of_nonneg_of_pos hF hC, ?_⟩
  intro L v s u β hβ hu hu₁ hL hE hN hFree
  have hU : u ^ (19 / 16 : ℝ) ≤ u := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 : ℝ) ≤ 19 / 16)
  have hUpper := le_trans (le_abs_self _) (hCorr L v s hβ hu hu₁ hL hE hN)
  have hErr := mul_le_mul_of_nonneg_left hU hC.le
  have hExcess : (s.massiveReferenceDefect β (u ^ (5 / 4 : ℝ)) + s.rescaledEnergyAboveKinetic) / L.val ^ 3 ≤
      (F + C) * u := by linarith only [hUpper, hFree, hErr]
  have hVol : 0 < L.val ^ 3 := pow_pos L.property _
  have h := (div_le_iff₀ hVol).1 hExcess
  exact (le_add_of_nonneg_right (s.rescaledEnergyAboveKinetic_nonneg hE)).trans h

set_option maxHeartbeats 850000 in
/-- The scattering estimate with integrated derivative moments implies the
normalized free-energy lower bound in a box at least as large as the
healing length. Its loss vanishes by taking the dilute limit at fixed
local radius and then shrinking that radius. -/
theorem exists_sharpScattering_rescaledFreeEnergy_lower {β₀ D F ε S Q R A : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) (v : Interaction)
      (s : FockSpectralTrial L v) {u β l q r₀ a G H obs : ℝ} (hβ : β₀ ≤ β),
      1 ≤ L.val → 0 < u → u ≤ u₀ → u ≤ l → l ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      Summable s.weightedSectorEnergy → s.meanParticles / L.val ^ 3 ≤ D →
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      0 ≤ q → q ≤ Q * u → 0 ≤ r₀ → r₀ ≤ R * u → 0 ≤ a → a ≤ A * u →
      G ≤ sharpScatteringWeightedMoment s u l 0 → H ≤ sharpScatteringWeightedMoment s u l 1 →
      (1 - ε) ^ 2 * a * obs - sharpScatteringReplacementError ε S q r₀ a l G H ≤
        (1 - ε) * s.modeExpectation (highMomentumKinetic L (-Real.log u)) + s.rescaledEnergyAboveKinetic →
      (1 - ε) ^ 2 * (a / u) * (obs / L.val ^ 3) - C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤
        (s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β) / u := by
  obtain ⟨B, hB, hDef⟩ := exists_sharpScattering_defect_le_volume hβ₀ hD hF
  obtain ⟨C₁, hC₁, u₀, hu₀, hSharp⟩ :=
    exists_sharpScattering_le_defect_add_interaction hβ₀ hB.le hε hS hQ hR hA
  obtain ⟨C₂, hC₂, hCorr⟩ := exists_sharpScattering_freeEnergy_pressureCorrection hβ₀ hD
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, u₀, hu₀, ?_⟩
  intro L v s u β l q r₀ a G H obs hβ hL hu hU hul hl₁ hSize hE hN hFree hq₀ hq hr₀₀ hr₀ ha₀ ha hG hH hLocal
  let m := u ^ (5 / 4 : ℝ)
  let V := L.val ^ 3
  have hV : 0 < V := pow_pos L.property _
  have hl := hu.trans_le hul
  have hu₁ := hul.trans hl₁
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have hDefect := hDef L v s hβ hu hu₁ hSize hE hN hFree
  have hLower := hSharp L v s hL hu hU hβ hm hul hl₁ hE hDefect hq₀ hq hr₀₀ hr₀ ha₀ ha hG hH hLocal
  have hNorm := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hLower hV.le) hu.le
  have hUnfold : ((1 - ε) ^ 2 * a * obs - C₁ * V * (u * l + u ^ 3 / l ^ 3)) / V / u =
      (1 - ε) ^ 2 * (a / u) * (obs / V) - C₁ * (l + u ^ 2 / l ^ 3) := by
    field_simp [hu.ne', hl.ne', hV.ne']
  change ((1 - ε) ^ 2 * a * obs - C₁ * V * (u * l + u ^ 3 / l ^ 3)) / V / u ≤ _ at hNorm
  rw [hUnfold] at hNorm
  have hPressure := le_trans (le_abs_self _) (hCorr L v s hβ hu hu₁ hSize hE hN)
  have hRatio : u ^ (19 / 16 : ℝ) / u = u ^ (3 / 16 : ℝ) := by
    rw [show (19 / 16 : ℝ) = 3 / 16 + 1 by norm_num, Real.rpow_add hu, Real.rpow_one,
      mul_div_cancel_right₀ _ hu.ne']
  have hPressure' := div_le_div_of_nonneg_right hPressure hu.le
  rw [sub_div, mul_div_assoc, hRatio] at hPressure'
  have hCost : C₁ * (l + u ^ 2 / l ^ 3) + C₂ * u ^ (3 / 16 : ℝ) ≤
      (C₁ + C₂) * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) := by
    nlinarith only [mul_nonneg hC₂.le (show 0 ≤ l + u ^ 2 / l ^ 3 by positivity),
      mul_nonneg hC₁.le (Real.rpow_nonneg hu.le (3 / 16 : ℝ))]
  change (1 - ε) ^ 2 * (a / u) * (obs / V) -
    (C₁ + C₂) * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤ _
  linarith only [hNorm, hPressure', hCost]

end
end BoseEinstein
