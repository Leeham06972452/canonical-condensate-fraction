import BoseEinstein.CuttingGibbsEnergy

/-!
# A priori free-energy and energy bounds for cutting and tiling

A fugacity bound controls the ideal trace from above. The separated-cell
lower bound is used at a reference temperature where the cells fit the
thermal width, and a spectral comparison carries it to the fixed temperature.
-/

namespace BoseEinstein

noncomputable section

private def thermalSideFactor (T : Temperature) : ℝ :=
  Real.sqrt T.val / (2 * Real.sqrt Real.pi)

private theorem thermalSideFactor_pos (T : Temperature) : 0 < thermalSideFactor T :=
  div_pos (Real.sqrt_pos.mpr T.property) (by positivity)

private theorem thermalSide_eq_side_mul_factor (b : Box) (T : Temperature) :
    thermalSide b T = b.side.val * thermalSideFactor T := by
  simp only [thermalSide, thermalSideFactor, mul_div_assoc]

private theorem thermalVolume_eq_volume_mul_factor (b : Box) (T : Temperature) :
    thermalVolume b T = b.volume * (thermalSideFactor T) ^ 3 := by
  rw [thermalVolume, thermalSide_eq_side_mul_factor, Box.volume, mul_pow]

private def freeEnergyLowerMagnitude (T : Temperature) (D : ℝ) : ℝ :=
  T.val * (D * Real.log 2 + (1 + thermalSideFactor T) ^ 3)

private theorem freeEnergyLowerMagnitude_nonneg (T : Temperature) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ freeEnergyLowerMagnitude T D :=
  mul_nonneg T.property.le (add_nonneg (mul_nonneg hD (Real.log_nonneg (by norm_num)))
    (pow_nonneg (by linarith [thermalSideFactor_pos T]) _))

theorem canonicalFreeEnergy_ge_fugacity_volume_bound (b : Box) (v : Interaction)
    (T : Temperature) {D : ℝ} (hL : 1 ≤ b.side.val) (hN : (b.particles : ℝ) ≤ D * b.volume)
    (hZ : 0 < interactionPartitionFunction b v T) :
    -(freeEnergyLowerMagnitude T D * b.volume) ≤ canonicalFreeEnergy b v T := by
  let Q := oneParticleHeatTrace b.side T
  let Z := interactionPartitionFunction b v T
  let a := thermalSideFactor T
  have hQ : Q ≤ (1 + a) ^ 3 * b.volume := by
    have h := oneParticleHeatTrace_le b.side T
    change Q ≤ (1 + thermalSide b T) ^ 3 at h
    refine h.trans ?_
    rw [thermalSide_eq_side_mul_factor, show (1 + a) ^ 3 * b.volume = (b.side.val * (1 + a)) ^ 3 by
      rw [Box.volume, mul_pow, mul_comm]]
    apply pow_le_pow_left₀ (by linarith [mul_nonneg b.side.property.le (thermalSideFactor_pos T).le])
    linarith
  have hz : 0 < (1 / 2 : ℝ) ^ b.particles := by positivity
  have h : (1 / 2 : ℝ) ^ b.particles * Z ≤ Real.exp Q :=
    (mul_le_mul_of_nonneg_left (interactionPartitionFunction_le_ideal b v T) hz.le).trans
      (by simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using
        idealPartitionFunction_fugacity_bound b T (z := 1 / 2) (by norm_num) le_rfl)
  have hlog := Real.log_le_log (mul_pos hz hZ) h
  rw [Real.log_mul hz.ne' hZ.ne', Real.log_pow, Real.log_exp,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at hlog
  have hNZ := mul_le_mul_of_nonneg_right hN (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hB : Real.log Z ≤ (D * Real.log 2 + (1 + a) ^ 3) * b.volume := by nlinarith
  have h := mul_le_mul_of_nonpos_left hB (neg_nonpos.mpr T.property.le)
  calc
    _ = -T.val * ((D * Real.log 2 + (1 + a) ^ 3) * b.volume) := by
      unfold freeEnergyLowerMagnitude
      dsimp only [a]
      ring
    _ ≤ _ := h

private theorem canonicalFreeEnergy_le_of_thermal_fit (v : Interaction) (T : Temperature)
    {r D : ℝ} (hr : confinementRange v < r) (hD : 0 < D)
    (hPacking : 54 * r ^ 3 * D ≤ 1) (hw : confinementWidth (T.val⁻¹ / 2) ≤ r) :
    ∃ C > (0 : ℝ), ∀ b : Box, 6 * r ≤ b.side.val → (b.particles : ℝ) ≤ D * b.volume →
      0 < interactionPartitionFunction b v T ∧ canonicalFreeEnergy b v T ≤ C * b.volume := by
  let a := thermalSideFactor T
  let p := min 1 (confinementLowerConstant * a ^ 3 / D)
  have hp : 0 < p := lt_min zero_lt_one (div_pos
    (mul_pos confinementLowerConstant_pos (pow_pos (thermalSideFactor_pos T) _)) hD)
  have hp₁ : p ≤ 1 := min_le_left _ _
  have hp₂ : p ≤ confinementLowerConstant * a ^ 3 / D := min_le_right _ _
  let C := 1 + T.val * (-(D * Real.log p))
  have hlog : Real.log p ≤ 0 := Real.log_nonpos hp.le hp₁
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg T.property.le (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hD.le hlog)))
  refine ⟨C, hC, fun b hL hN ↦ ?_⟩
  let Z := interactionPartitionFunction b v T
  let N := b.particles
  let V := b.volume
  have hr₀ : 0 < r := (confinementRange_pos v).trans hr
  have hρ : b.density ≤ D := (div_le_iff₀ b.volume_pos).mpr hN
  have hB := interactionPartitionFunction_ge_thermalVolume b v T hr hw hL
    ((mul_le_mul_of_nonneg_left hρ (by positivity)).trans hPacking)
  rw [thermalVolume_eq_volume_mul_factor] at hB
  have hP : p ^ N ≤ Z := by
    have hFact : (N.factorial : ℝ) ≤ (D * V) ^ N :=
      (by exact_mod_cast Nat.factorial_le_pow N : (N.factorial : ℝ) ≤ (N : ℝ) ^ N).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hN N)
    have hstep : p * (D * V) ≤ confinementLowerConstant * (V * a ^ 3) := by
      calc
        _ ≤ (confinementLowerConstant * a ^ 3 / D) * (D * V) :=
          mul_le_mul_of_nonneg_right hp₂ (mul_nonneg hD.le b.volume_pos.le)
        _ = _ := by field_simp [hD.ne']
    refine le_trans ?_ hB
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos N)).mpr
    calc
      _ ≤ p ^ N * (D * V) ^ N := mul_le_mul_of_nonneg_left hFact (pow_nonneg hp.le _)
      _ = (p * (D * V)) ^ N := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hp.le (mul_nonneg hD.le b.volume_pos.le)) hstep _
  have hZ : 0 < Z := (pow_pos hp N).trans_le hP
  refine ⟨hZ, ?_⟩
  have hLog := Real.log_le_log (pow_pos hp N) hP
  rw [Real.log_pow] at hLog
  have hLog' := (mul_le_mul_of_nonpos_right hN hlog).trans hLog
  have hF := mul_le_mul_of_nonpos_left hLog' (neg_nonpos.mpr T.property.le)
  have hV := b.volume_pos.le
  unfold canonicalFreeEnergy
  change -T.val * Real.log Z ≤ C * V
  dsimp only [C]
  nlinarith

private theorem exists_reference_temperature_for_cutting (T : Temperature) {r : ℝ} (hr : 0 < r) :
    ∃ R : Temperature, T.val ≤ R.val ∧ confinementWidth (R.val⁻¹ / 2) ≤ r := by
  let R : Temperature := ⟨T.val + (r ^ 2)⁻¹,
    add_pos_of_pos_of_nonneg T.property (inv_nonneg.mpr (sq_nonneg r))⟩

  have hR : (r ^ 2)⁻¹ ≤ R.val := by dsimp only [R]; exact le_add_of_nonneg_left T.property.le
  refine ⟨R, le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg r)), ?_⟩
  have hinv := inv_anti₀ (inv_pos.mpr (pow_pos hr _)) hR
  rw [inv_inv] at hinv
  have hs := Real.sqrt_le_sqrt hinv
  rw [Real.sqrt_sq hr.le] at hs
  unfold confinementWidth
  rw [show 2 * (R.val⁻¹ / 2) = R.val⁻¹ by ring]
  exact (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 100)).trans hs

set_option maxHeartbeats 650000 in
/-- The specific free energy and the specific mean energy stay bounded
on all sectors below the packing density at the fixed temperature. -/
theorem exists_fixedDensity_canonical_energy_bounds (v : Interaction) (T : Temperature)
    {r D : ℝ} (hr : confinementRange v < r) (hD : 0 < D) (hPacking : 54 * r ^ 3 * D ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : Box, 1 ≤ b.side.val → 6 * r ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume →
      0 < interactionPartitionFunction b v T ∧ |canonicalFreeEnergy b v T| ≤ C * b.volume ∧
        canonicalMeanEnergy b v T ≤ C * b.volume := by
  obtain ⟨R, hTR, hFit⟩ := exists_reference_temperature_for_cutting T ((confinementRange_pos v).trans hr)
  obtain ⟨U, hU, hRef⟩ := canonicalFreeEnergy_le_of_thermal_fit v R hr hD hPacking hFit
  let L (S : Temperature) := freeEnergyLowerMagnitude S D
  have hL (S : Temperature) : 0 ≤ L S := freeEnergyLowerMagnitude_nonneg S hD.le
  let A := 3 * U + L (doubleTemperature R) + L T
  let C := 2 * A + L (doubleTemperature T)
  have hA : 0 < A := by dsimp only [A]; linarith [hL (doubleTemperature R), hL T]
  have hC : 0 < C := by dsimp only [C]; linarith [hL (doubleTemperature T)]
  refine ⟨C, hC, fun b hS hR hN ↦ ?_⟩
  let V := b.volume
  have hV : 0 ≤ V := b.volume_pos.le
  have ⟨hZR, hFR⟩ := hRef b hR hN
  have hZ := interactionPartitionFunction_pos_of_pos b v R T hZR
  have hZR₂ := interactionPartitionFunction_pos_of_pos b v R (doubleTemperature R) hZR
  have hZ₂ := interactionPartitionFunction_pos_of_pos b v R (doubleTemperature T) hZR
  have hF₀ := canonicalFreeEnergy_ge_fugacity_volume_bound b v T hS hN hZ
  have hFR₂ := canonicalFreeEnergy_ge_fugacity_volume_bound b v (doubleTemperature R) hS hN hZR₂
  have hFT₂ := canonicalFreeEnergy_ge_fugacity_volume_bound b v (doubleTemperature T) hS hN hZ₂
  have hER : canonicalMeanEnergy b v R ≤ (2 * U + L (doubleTemperature R)) * V := by
    have h := canonicalMeanEnergy_le_doubleFreeEnergy b v R hZR
    change -(L (doubleTemperature R) * V) ≤ _ at hFR₂
    nlinarith
  let a := T.val / R.val
  have ha : 0 ≤ a := div_nonneg T.property.le R.property.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ R.property).mpr (by rwa [one_mul])
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have hF₁ : canonicalFreeEnergy b v T ≤ A * V := by
    calc
      _ ≤ a * canonicalFreeEnergy b v R + (1 - a) * canonicalMeanEnergy b v R :=
        canonicalFreeEnergy_le_reference_meanEnergy b v T R hZR
      _ ≤ a * (U * V) + (1 - a) * ((2 * U + L (doubleTemperature R)) * V) :=
        add_le_add (mul_le_mul_of_nonneg_left hFR ha) (mul_le_mul_of_nonneg_left hER hb)
      _ ≤ _ := by
        dsimp only [A]
        nlinarith [mul_le_of_le_one_left (mul_nonneg hU.le hV) ha₁,
          mul_le_of_le_one_left (mul_nonneg (show 0 ≤ 2 * U + L (doubleTemperature R) by
            linarith [hL (doubleTemperature R)]) hV) (show 1 - a ≤ 1 by linarith),
          mul_nonneg (hL T) hV]
  have hAC : A ≤ C := by dsimp only [C]; linarith [hL (doubleTemperature T)]
  have hLT : L T ≤ C := by dsimp only [C, A]; linarith [hL (doubleTemperature T), hL T, hL (doubleTemperature R)]
  refine ⟨hZ, abs_le.mpr ⟨?_, hF₁.trans (mul_le_mul_of_nonneg_right hAC hV)⟩, ?_⟩
  · exact (neg_le_neg (mul_le_mul_of_nonneg_right hLT hV)).trans hF₀
  · have h := canonicalMeanEnergy_le_doubleFreeEnergy b v T hZ
    change -(L (doubleTemperature T) * V) ≤ _ at hFT₂
    dsimp only [C]
    nlinarith

end
end BoseEinstein
