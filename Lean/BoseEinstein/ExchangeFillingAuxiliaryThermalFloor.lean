import BoseEinstein.TrialUpperEnergy

/-! The thermal-density floor for the actual finite auxiliary Fock trial. -/
namespace BoseEinstein

open Filter
open scoped Topology

open private summable_rescaledCycleTime_rpow from BoseEinstein.RescaledIdealMassError

noncomputable section

/-- The continuum pressure loss from a positive mass is bounded below by
the mass times the thermal density at the massive end of the interval. -/
theorem massiveIdealContinuumDensity_mul_le_pressure_loss {β m : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) :
    β * m * massiveIdealContinuumDensity β m ≤
      idealContinuumLogPressure β - massiveIdealContinuumLogPressure β m := by
  let t (n : ℕ) := rescaledCycleTime β n
  let a (n : ℕ) := t n ^ (-(3 / 2 : ℝ))
  let z (n : ℕ) := massiveCycleWeight β m n
  let w (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hA : Summable a := summable_rescaledCycleTime_rpow hβ (by norm_num)
  have ha (n : ℕ) : 0 ≤ a n := Real.rpow_nonneg (rescaledCycleTime_pos hβ n).le _
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hw₁ (n : ℕ) : w n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hz (n : ℕ) : z n ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (rescaledCycleTime_pos hβ n).le) hm)
  have hz₀ (n : ℕ) : 0 ≤ z n := Real.exp_nonneg _
  have hZa : Summable (fun n ↦ z n * a n) := hA.of_nonneg_of_le
    (fun n ↦ mul_nonneg (hz₀ n) (ha n)) (fun n ↦ mul_le_of_le_one_left (ha n) (hz n))
  have hWa : Summable (fun n ↦ w n * a n) := hA.of_nonneg_of_le
    (fun n ↦ mul_nonneg (hw n) (ha n)) (fun n ↦ mul_le_of_le_one_left (ha n) (hw₁ n))
  have hWZa : Summable (fun n ↦ w n * z n * a n) := hWa.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (hw n) (hz₀ n)) (ha n))
    (fun n ↦ mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw n) (hz n)) (ha n))
  have hTerm (n : ℕ) : (β * m) * (z n * a n) ≤ w n * a n - w n * z n * a n := by
    have hExp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t n * m)) (hz₀ n)
    have hCancel : Real.exp (t n * m) * z n = 1 := by
      change Real.exp (t n * m) * Real.exp (-t n * m) = 1
      rw [← Real.exp_add, show t n * m + -t n * m = 0 by ring, Real.exp_zero]
    rw [hCancel] at hExp
    have hNext := mul_le_mul_of_nonneg_right hExp (mul_nonneg (hw n) (ha n))
    have hScale : w n * t n = β := by
      dsimp only [w, t, rescaledCycleTime]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_mul]
    calc
      _ = (1 + t n * m) * z n * (w n * a n) - w n * z n * a n := by
        rw [show (1 + t n * m) * z n * (w n * a n) - w n * z n * a n =
          (w n * t n) * m * (z n * a n) by ring, hScale]
      _ ≤ _ := by linarith only [hNext]
  have h := (hZa.mul_left (β * m)).tsum_le_tsum hTerm (hWa.sub hWZa)
  rw [tsum_mul_left, hWa.tsum_sub hWZa] at h
  rw [← massiveIdealContinuumLogPressure_zero hβ,
    massiveIdealContinuumLogPressure_eq_heatSeries hβ hm,
    massiveIdealContinuumLogPressure_eq_heatSeries hβ (le_refl (0 : ℝ))]
  simp only [massiveCycleWeight, mul_zero, Real.exp_zero, mul_one]
  exact h

/-- The interacting Fock trial at finite volume must pay ideal free energy
for a deficit of its mean below the massive thermal density. -/
theorem FockSpectralTrial.massiveThermalDensity_sub_mean_le
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (hE : Summable s.weightedSectorEnergy) :
    m * (massiveIdealContinuumDensity β m - s.meanParticles / L.val ^ 3) ≤
      s.rescaledFreeEnergy hβ / L.val ^ 3 + idealContinuumLogPressure β / β +
        (52 / L.val ^ 3) * idealLogWeight (β * m) / β := by
  have hNonneg := add_nonneg (s.massiveReferenceDefect_nonneg hβ hm hE)
    (s.rescaledEnergyAboveKinetic_nonneg hE)
  rw [s.massiveReferenceDefect_add_energyAboveKinetic hβ hE] at hNonneg
  have hV : 0 < L.val ^ 3 := pow_pos L.property _
  have hFree := div_nonneg hNonneg hV.le
  rw [add_div, add_div, mul_div_assoc, div_right_comm (massiveIdealLogPartition L β m)] at hFree
  have hUpper := div_le_div_of_nonneg_right (massiveIdealLogPartition_div_volume_bounds L hβ hm).2 hβ.le
  rw [add_div] at hUpper
  have hLoss := div_le_div_of_nonneg_right
    (massiveIdealContinuumDensity_mul_le_pressure_loss hβ hm.le) hβ.le
  rw [sub_div, show β * m * massiveIdealContinuumDensity β m / β =
    m * massiveIdealContinuumDensity β m by field_simp] at hLoss
  linarith only [hFree, hUpper, hLoss]

/-- On healing-size tori, an upper bound of order u above the ideal pressure
forces the correct thermal density floor, uniformly over the auxiliary state
and the torus side. -/
theorem exists_exchangeFilling_auxiliaryThermalDensity_sub_mean_le
    {βstar F : ℝ} (hβstar : 0 < βstar) (hF : 0 ≤ F) :
    ∃ C > (0 : ℝ), ∀ (H : SideLength) (v : Interaction) (s : FockSpectralTrial H v)
      {u β : ℝ} (hβ : βstar ≤ β), 0 < u → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ H.val →
      Summable s.weightedSectorEnergy →
      s.rescaledFreeEnergy (hβstar.trans_le hβ) / H.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - s.meanParticles / H.val ^ 3 ≤ C * u ^ (1 / 8 : ℝ) := by
  obtain ⟨B, hB, hBulk⟩ := exists_massiveIdealContinuumDensity_mass_bound
  let C := B * βstar ^ (-(5 / 4 : ℝ)) + F + 52 / βstar ^ 2
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro H v s u β hβ hu hu₁ hH hE hFree
  let m := u ^ (1 / 2 : ℝ)
  have hβ₀ := hβstar.trans_le hβ
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have hSquare : m ^ 2 = u := by
    dsimp only [m]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hu.le]
  have hInv : m⁻¹ ≤ H.val := by
    dsimp only [m]
    rwa [← Real.rpow_neg hu.le]
  have hVolume : (H.val ^ 3)⁻¹ ≤ m ^ 3 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr H.property.le) ((inv_le_iff_one_le_mul₀ H.property).mpr
      (by
        have h := mul_le_mul_of_nonneg_right hInv hm.le
        rw [inv_mul_cancel₀ hm.ne'] at h
        simpa only [mul_comm H.val m] using h)) 3
  have hLog : idealLogWeight (β * m) ≤ (β * m)⁻¹ :=
    (idealLogWeight_le_log_one_add_inv_gap (mul_pos hβ₀ hm)).trans
      (by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + (β * m)⁻¹ by positivity)
        linarith only [h])
  have hβinv : β⁻¹ ≤ βstar⁻¹ := inv_anti₀ hβstar hβ
  have hFinite : (52 / H.val ^ 3) * idealLogWeight (β * m) / β ≤ (52 / βstar ^ 2) * u := by
    have hFactor : 0 ≤ (52 : ℝ) / H.val ^ 3 :=
      div_nonneg (by norm_num) (pow_nonneg H.property.le 3)
    have hSeed := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLog hFactor) hβ₀.le
    refine hSeed.trans ?_
    calc
      _ = 52 * ((H.val ^ 3)⁻¹ * m⁻¹) * (β⁻¹) ^ 2 := by
        rw [mul_inv_rev]
        ring
      _ ≤ 52 * (m ^ 3 * m⁻¹) * (βstar⁻¹) ^ 2 := by
        gcongr
      _ = _ := by
        rw [show m ^ 3 * m⁻¹ = m ^ 2 by field_simp, hSquare]
        ring
  have hTherm := s.massiveThermalDensity_sub_mean_le hβ₀ hm hE
  have hMassMean : massiveIdealContinuumDensity β m - s.meanParticles / H.val ^ 3 ≤
      (F + 52 / βstar ^ 2) * m := by
    apply (mul_le_mul_iff_right₀ hm).mp
    rw [show m * ((F + 52 / βstar ^ 2) * m) =
      (F + 52 / βstar ^ 2) * u by rw [← hSquare]; ring]
    linarith only [hTherm, hFree, hFinite]
  have hPower : m ^ (1 / 4 : ℝ) = u ^ (1 / 8 : ℝ) := by
    dsimp only [m]
    rw [← Real.rpow_mul hu.le]
    norm_num
  have hSmall : m ≤ u ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hBeta : β ^ (-(5 / 4 : ℝ)) ≤ βstar ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hβstar hβ (by norm_num)
  have hD := (hBulk hβ₀ hm).2
  rw [hPower] at hD
  have hD' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBeta hB.le)
    (Real.rpow_nonneg hu.le (1 / 8 : ℝ))
  have hM := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ F + 52 / βstar ^ 2 by positivity)
  dsimp only [C]
  linarith only [hMassMean, hD, hD', hM]

/-- Every limiting density in the auxiliary comparison is at least the
limiting thermal density, even on a refinement of an ordered filter. -/
theorem exchangeFilling_auxiliaryThermalDensity_le_limit
    {ι : Type*} {l : Filter ι} [l.NeBot] (H : ι → SideLength) (v : ι → Interaction)
    (s : ∀ i, FockSpectralTrial (H i) (v i)) {u β : ι → ℝ} (hβpos : ∀ i, 0 < β i)
    {βstar F b₀ d₀ : ℝ} (hβstar : 0 < βstar) (hF : 0 ≤ F)
    (hu : Tendsto u l (𝓝 0))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (hd : Tendsto (fun i ↦ (s i).meanParticles / (H i).val ^ 3) l (𝓝 d₀))
    (hBounds : ∀ᶠ i in l, βstar ≤ β i ∧ 0 < u i ∧ u i ^ (-(1 / 2 : ℝ)) ≤ (H i).val ∧
      Summable (s i).weightedSectorEnergy ∧
      (s i).rescaledFreeEnergy (hβpos i) / (H i).val ^ 3 + idealContinuumLogPressure (β i) / β i ≤ F * u i) :
    b₀ ≤ d₀ := by
  obtain ⟨C, _, hMain⟩ := exists_exchangeFilling_auxiliaryThermalDensity_sub_mean_le hβstar hF
  have hPow : Tendsto (fun i ↦ u i ^ (1 / 8 : ℝ)) l (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1 / 8 : ℝ)
      (Or.inr (by norm_num))).tendsto.comp hu)
    simpa only [Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0), Function.comp_def] using h
  have hZero : Tendsto (fun i ↦ C * u i ^ (1 / 8 : ℝ)) l (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul C
  have hBound : ∀ᶠ i in l,
      zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) - (s i).meanParticles / (H i).val ^ 3 ≤
        C * u i ^ (1 / 8 : ℝ) := by
    filter_upwards [hBounds, hu.eventually_lt_const zero_lt_one] with i hi hOne
    exact hMain (H i) (v i) (s i) hi.1 hi.2.1 hOne.le hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto (hb.sub hd) hZero hBound)

end
end BoseEinstein
