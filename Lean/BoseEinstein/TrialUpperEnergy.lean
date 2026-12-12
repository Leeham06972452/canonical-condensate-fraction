import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy

/-!
# Uniform specific energy of the upper trial

The ideal variational inequality at half the physical kinetic energy
and chemical potential `-1` gives the finite-energy bound needed when
passing from number-diagonal trials to canonical bulk free energy.
-/

namespace BoseEinstein

noncomputable section

theorem FockSpectralTrial.massiveReferenceDefect_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hE : Summable s.weightedSectorEnergy) : 0 ≤ s.massiveReferenceDefect β m := by
  let g := idealModeGap L β m
  have hg (k : Mode) : 0 < g k := mul_pos hβ (add_pos_of_nonneg_of_pos
    (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
  have hS : Summable (fun k ↦ Real.exp (-g k)) := summable_massiveIdealModeWeight L hβ m
  have hG (k : Mode) : g k ≤ (β * rescaledKineticCoefficient) * momentumNorm L k ^ 2 + β * m :=
    le_of_eq (by unfold g idealModeGap; ring)
  have h := (s.expectedRemovedGap_le_defect ⟨1, one_pos⟩ hE g (fun _ ↦ 0)
    (fun _ ↦ le_rfl) (by simpa only [sub_zero] using hg)
    (by simpa only [sub_zero] using hS) hG).2
  simp only [occupationGapEnergy, mul_zero, Finset.sum_const_zero, tsum_zero, sub_zero,
    sub_self, add_zero] at h
  exact div_nonneg h hβ.le

/-- The rescaled energy of a Fock trial is controlled by its free energy,
number mean and the half-kinetic ideal pressure. -/
theorem FockSpectralTrial.half_rescaledEnergy_le {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β) (hE : Summable s.weightedSectorEnergy) :
    rescaledKineticCoefficient / 2 * (∑' n, s.weightedSectorEnergy n) ≤
      s.rescaledFreeEnergy hβ + s.meanParticles + massiveIdealLogPartition L (β / 2) 2 / β := by
  have hHalf := half_pos hβ
  have h := s.massiveReferenceDefect_add_energyAboveKinetic (m := 2) hHalf hE
  have h₀ := add_nonneg (s.massiveReferenceDefect_nonneg hHalf (by norm_num : (0 : ℝ) < 2) hE)
    (s.rescaledEnergyAboveKinetic_nonneg hE)
  rw [h] at h₀
  let E := ∑' n, s.weightedSectorEnergy n
  change 0 ≤ rescaledKineticCoefficient * (E - ((β / 2) * rescaledKineticCoefficient)⁻¹ * s.entropy) +
      2 * s.meanParticles + massiveIdealLogPartition L (β / 2) 2 / (β / 2) at h₀
  change rescaledKineticCoefficient / 2 * E ≤
    rescaledKineticCoefficient * (E - (β * rescaledKineticCoefficient)⁻¹ * s.entropy) +
      s.meanParticles + massiveIdealLogPartition L (β / 2) 2 / β
  have hEq (t : ℝ) (ht : 0 < t) : rescaledKineticCoefficient * ((t * rescaledKineticCoefficient)⁻¹ * s.entropy) =
      s.entropy / t := by
    field_simp [ht.ne', rescaledKineticCoefficient_pos.ne']
  rw [mul_sub, hEq _ hHalf] at h₀
  rw [mul_sub, hEq _ hβ]
  rw [show s.entropy / (β / 2) = 2 * (s.entropy / β) by ring,
    show massiveIdealLogPartition L (β / 2) 2 / (β / 2) =
      2 * (massiveIdealLogPartition L (β / 2) 2 / β) by ring] at h₀
  linarith only [h₀]

private theorem exists_halfKinetic_pressure_le {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {β : ℝ}, 1 ≤ L.val → β₀ ≤ β →
      massiveIdealLogPartition L (β / 2) 2 / β / L.val ^ 3 ≤ C := by
  let P := zetaFiveHalves * (β₀ / 2) ^ (-(3 / 2 : ℝ))
  let Q := 52 * Real.log (1 + β₀⁻¹)
  have hζ : 0 ≤ zetaFiveHalves := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hP : 0 ≤ P := mul_nonneg hζ (Real.rpow_nonneg (half_pos hβ₀).le _)
  have hQlog : 0 ≤ Real.log (1 + β₀⁻¹) := Real.log_nonneg
    (le_add_of_nonneg_right (inv_nonneg.mpr hβ₀.le))
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) hQlog
  refine ⟨(P + Q) / β₀ + 1, by positivity, fun L {β} hL hβ ↦ ?_⟩
  have hβ' := hβ₀.trans_le hβ
  have hV : 1 ≤ L.val ^ 3 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 3
  have hBulk : massiveIdealContinuumLogPressure (β / 2) 2 ≤ P := by
    refine (massiveIdealContinuumLogPressure_le (half_pos hβ') (by norm_num)).trans ?_
    unfold idealContinuumLogPressure P
    rw [mul_comm ((β / 2) ^ (-(3 / 2 : ℝ)))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hβ₀) (by linarith only [hβ] : β₀ / 2 ≤ β / 2)
        (by norm_num : (-(3 / 2) : ℝ) ≤ 0))
      hζ
  have hGap : (β / 2) * 2 = β := by ring
  have hWeight : idealLogWeight β ≤ Real.log (1 + β₀⁻¹) :=
    (idealLogWeight_le_log_one_add_inv_gap hβ').trans (Real.log_le_log (by positivity)
      (add_le_add_right (inv_anti₀ hβ₀ hβ) 1))
  have hBox := (massiveIdealLogPartition_div_volume_bounds L (half_pos hβ') (by norm_num : (0 : ℝ) < 2)).2
  rw [hGap] at hBox
  have hImage : (52 / L.val ^ 3) * idealLogWeight β ≤ Q := by
    refine (mul_le_mul_of_nonneg_left hWeight (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hV) hQlog
  calc
    _ = (massiveIdealLogPartition L (β / 2) 2 / L.val ^ 3) / β := by ring
    _ ≤ (P + Q) / β := div_le_div_of_nonneg_right (hBox.trans (add_le_add hBulk hImage)) hβ'.le
    _ ≤ (P + Q) / β₀ := div_le_div_of_nonneg_left (add_nonneg hP hQ) hβ₀ hβ
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

/-- A bound for the free energy and the particle density gives a uniform
bound for the interacting energy density, including in the cold limit. -/
theorem exists_trialUpper_rescaledEnergy_density_le {β₀ F N : ℝ}
    (hβ₀ : 0 < β₀) (hF : 0 ≤ F) (hN : 0 ≤ N) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) (v : Interaction) (s : FockSpectralTrial L v)
      {β : ℝ} (hβ : β₀ ≤ β), 1 ≤ L.val → Summable s.weightedSectorEnergy →
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 ≤ F → s.meanParticles / L.val ^ 3 ≤ N →
      rescaledKineticCoefficient * (∑' n, s.weightedSectorEnergy n) / L.val ^ 3 ≤ C := by
  obtain ⟨C, hC, hPr⟩ := exists_halfKinetic_pressure_le hβ₀
  refine ⟨2 * (F + N + C), by positivity, fun L v s {β} hβ hL hE hFree hNum ↦ ?_⟩
  have hV : 0 ≤ L.val ^ 3 := by positivity
  have h := div_le_div_of_nonneg_right (s.half_rescaledEnergy_le (hβ₀.trans_le hβ) hE) hV
  rw [add_div, add_div] at h
  calc
    _ = 2 * ((rescaledKineticCoefficient / 2 * (∑' n, s.weightedSectorEnergy n)) / L.val ^ 3) := by ring
    _ ≤ 2 * (F + N + C) := mul_le_mul_of_nonneg_left
      (h.trans (add_le_add (add_le_add hFree hNum) (hPr L hL hβ))) (by norm_num)

end
end BoseEinstein
