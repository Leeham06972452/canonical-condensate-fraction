import BoseEinstein.CanonicalTerminalShortCyclePhysicalLimit
import BoseEinstein.LocalEquilibriumCriticalFreeEnergy

/-! # Bounded half-increment entropy for the fixed-length thermal insertions -/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

noncomputable section

private theorem tendsto_remove_fixedLabels_thermodynamic {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    Tendsto (fun B : Box ↦ B.withParticles (B.particles - k)) (thermodynamic ρ) (thermodynamic ρ) := by
  apply tendsto_box_withParticles_of_density
  have hVol : Tendsto Box.volume (thermodynamic ρ) atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic ρ)
  have hInv : Tendsto (fun B : Box ↦ (k : ℝ) / B.volume) (thermodynamic ρ) (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hVol).const_mul (k : ℝ)
  have h := (tendsto_density_thermodynamic ρ).sub hInv
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_atTop.mp (tendsto_canonicalParticleCount_thermodynamic hρ) (k : ℝ)] with B hB
  simp only [Nat.cast_sub (show k ≤ B.particles by exact_mod_cast hB), Box.density, sub_div]

set_option maxHeartbeats 1500000 in
/-- The checked leading pressure bounds at the full and doubled
temperature yield the fixed-cycle bath entropy input at every finite
positive inverse temperature with thermal fraction at most one. -/
theorem eventually_canonicalShortCycleBath_halfIncrementEntropy
    {ι : Type*} {dilute : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) (T : ι → Temperature) {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hZ : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), 0 < interactionPartitionFunction b v (T u)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      0 < interactionPartitionFunction (b.withParticles (b.particles - k)) v (T u) ∧
      ∀ j : Fin (b.particles - k),
        klDiv (canonicalHalfIncrementLaw (b.withParticles (b.particles - k)) v (T u) j)
          (freeHalfIncrementLaw ((T u).val⁻¹ / 2)) ≤ ENNReal.ofReal K := by
  let T' (u : ι) := doubleTemperature (T u)
  let C := |idealContinuumLogPressure (β / 2)| + 3
  have hC : 0 < C := by dsimp only [C]; positivity
  have hTemp' : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T' u)) dilute (𝓝 (β / 2)) := by
    refine (hTemp.div_const 2).congr ?_
    intro u
    unfold scaledInverseTemperature T' doubleTemperature
    change (4 * Real.pi / (densityLength (ρ u) ^ 2 * (T u).val)) / 2 =
      4 * Real.pi / (densityLength (ρ u) ^ 2 * (2 * (T u).val))
    field_simp [(T u).property.ne', (densityLength_pos (hρ u)).ne']
  have hPressure : Tendsto (fun u ↦ idealContinuumLogPressure (scaledInverseTemperature (ρ u) (T' u)))
      dilute (𝓝 (idealContinuumLogPressure (β / 2))) := by
    unfold idealContinuumLogPressure
    exact (hTemp'.rpow_const (Or.inl (half_pos hβ).ne')).mul_const _
  have hUpper := eventually_canonicalLogPartition_div_scaledVolume_le_idealPressure v ρ hρ hρ₀
    T' ρ hρ hρ₀ hTemp' 1 zero_lt_one
  have hLower := eventually_interactingLogPartition_ge_idealPressure v ρ hρ hρ₀ T hβ hTemp hThermal 1 zero_lt_one
  refine ⟨2 * (C + 1), by positivity, fun k ↦ ?_⟩
  filter_upwards [hUpper, hLower, hZ, (tendsto_order.1 hPressure).2 (C - 1)
    (by dsimp only [C]; linarith only [le_abs_self (idealContinuumLogPressure (β / 2))])]
    with u hu hl hz hp
  have hDens : ∀ᶠ B in thermodynamic (ρ u), ρ u / 2 ≤ B.density :=
    ((tendsto_order.1 (tendsto_density_thermodynamic (ρ u))).1 _ (half_lt_self (hρ u))).mono fun _ h ↦ h.le
  have hShift := tendsto_remove_fixedLabels_thermodynamic (hρ u) k
  filter_upwards [hShift.eventually hu, hShift.eventually hl, hShift.eventually hz, hShift.eventually hDens]
    with b hU hL hBath hD
  let B := b.withParticles (b.particles - k)
  let V := (scaledBox (hρ u) B).volume
  have hV : 0 < V := (scaledBox (hρ u) B).volume_pos
  have hP : 0 ≤ idealContinuumLogPressure (scaledInverseTemperature (ρ u) (T u)) := by
    unfold idealContinuumLogPressure
    exact mul_nonneg (Real.rpow_nonneg (scaledInverseTemperature_pos (hρ u) (T u)).le _)
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)
  have hUpperReal : Real.log (interactionPartitionFunction B v (T' u)) / V ≤ C := by
    change Real.log (interactionPartitionFunction B v (T' u)) / V < _ at hU
    linarith only [hU, hp]
  have hLowerReal : -1 ≤ Real.log (interactionPartitionFunction B v (T u)) / V := by
    change _ ≤ Real.log (interactionPartitionFunction B v (T u)) / V + 1 at hL
    linarith only [hL, hP]
  have hM : V ≤ 2 * (B.particles : ℝ) := by
    change ρ u / 2 ≤ B.particles / B.volume at hD
    unfold V
    rw [scaledBox_volume (hρ u)]
    linarith only [(le_div_iff₀ B.volume_pos).mp hD]
  refine ⟨hBath, fun j ↦ (klDiv_canonicalHalfIncrementLaw_le_log_partitionRatio B v (T u) hBath j).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hDouble := interactionPartitionFunction_pos_of_pos B v (T u) (T' u) hBath
  rw [Real.log_div hDouble.ne' hBath.ne']
  apply (div_le_iff₀ (Nat.cast_pos.mpr j.pos)).mpr
  have h₁ := (div_le_iff₀ hV).mp hUpperReal
  have h₂ := (le_div_iff₀ hV).mp hLowerReal
  calc
    _ ≤ (C + 1) * V := by linarith only [h₁, h₂]
    _ ≤ (C + 1) * (2 * (B.particles : ℝ)) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

end
end BoseEinstein
