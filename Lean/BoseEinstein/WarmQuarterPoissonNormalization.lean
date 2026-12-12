import BoseEinstein.WarmQuarterThermalRestoration
import BoseEinstein.BelowCriticalTemperatureScales
import BoseEinstein.CanonicalDensityDilationGeneral

/-! Uniform Poisson concentration for the fixed thermal cycles in the warm probes. -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped ENNReal Topology
open private volume_torus_univ from BoseEinstein.UniformRootContact

noncomputable section

private theorem warmQuarter_scaledInverseTemperature_densityDilation {ρ : ℝ}
    (hρ : 0 < ρ) (T : Temperature) :
    scaledInverseTemperature 1 (densityDilationTemperature hρ T) = scaledInverseTemperature ρ T := by
  rw [scaledInverseTemperature_eq_reducedTemperature hρ T]
  simp only [scaledInverseTemperature, densityLength, Real.one_rpow, one_pow, one_mul,
    densityDilationTemperature_eq_reducedTemperature]

private theorem warmQuarter_thermalDensity_eq {θ : ℝ} (hθ : 0 < θ) :
    zetaThreeHalves * ((4 * Real.pi) / (idealTemperature 1 * θ)) ^ (-(3 / 2 : ℝ)) =
      θ ^ (3 / 2 : ℝ) := by
  let τ : Temperature := ⟨idealTemperature 1 * θ, mul_pos (idealTemperature_pos one_pos) hθ⟩
  convert scaledIdealDensity_eq one_pos τ using 2
  · simp only [scaledInverseTemperature, densityLength, Real.one_rpow, one_pow, one_mul, τ]
  · rw [show τ.val = idealTemperature 1 * θ from rfl, mul_comm,
      mul_div_cancel_right₀ _ (idealTemperature_pos one_pos).ne']

/-- The ideal reference partition in density units has the same mass fugacity. -/
theorem warmQuarter_logIdealMassivePartition_densityDilation (b : Box) (T : Temperature)
    {ρ mass : ℝ} (hρ : 0 < ρ) (hMass : 0 < mass) (k : ℕ) :
    Real.log (longProbe_idealMassivePartition (scaledBox hρ b)
      (densityDilationTemperature hρ T) mass k).toReal =
      Real.log (longProbe_idealMassivePartition b T mass k).toReal := by
  rw [log_longProbe_idealMassivePartition_eq _ _ hMass,
    log_longProbe_idealMassivePartition_eq _ _ hMass,
    ← massiveIdealLogPartition_scaledBox_eq_physical b T hρ mass]
  have h := warmQuarter_scaledInverseTemperature_densityDilation hρ T
  have hNative : 4 * Real.pi / (densityDilationTemperature hρ T).val = scaledInverseTemperature ρ T := by
    rwa [scaledInverseTemperature, densityLength, Real.one_rpow, one_pow, one_mul] at h
  rw [hNative]

private theorem warmQuarter_poissonMean_ge (b : Box) (T : Temperature) (mass : ℝ) (n : ℕ) :
    (idealCycleCoefficient (scaledInverseTemperature 1 T) n * Real.exp (-(mass * (n + 1 : ℕ))) /
      (n + 1 : ℕ)) * b.volume ≤ warmQuarterThermalPoissonMean b T mass n := by
  have hReturn := (scaledCycleReturn_bounds one_pos b T n).1
  rw [div_one] at hReturn
  have hScaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hReturn b.volume_pos.le) (Real.exp_nonneg (-(mass * (n + 1 : ℕ))))
  have hDiv := div_le_div_of_nonneg_right hScaled (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
  unfold warmQuarterThermalPoissonMean longProbe_freeCycleCoefficient
  convert hDiv using 1 <;> ring

private theorem warmQuarter_fieldNormalization_le (b : Box) (T : Temperature)
    (D : Set (Torus b.side)) {strength : ℝ} (hs : 0 ≤ strength) :
    strength / T.val * ((b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3)) ≤
      (strength / T.val * b.density) * b.volume := by
  have hVol : (volume : Measure (Torus b.side)).real D ≤ b.side.val ^ 3 := by
    have hUniv : (volume : Measure (Torus b.side)) univ ≠ ∞ := by rw [volume_torus_univ]; exact ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_mono hUniv (measure_mono (subset_univ D) :
      (volume : Measure (Torus b.side)) D ≤ volume univ)
    simpa only [Measure.real, volume_torus_univ, ENNReal.toReal_ofReal (pow_nonneg b.side.property.le 3)] using h
  have hRatio := (div_le_one (pow_pos b.side.property 3)).mpr hVol
  calc
    _ ≤ strength / T.val * ((b.particles : ℝ) * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRatio (Nat.cast_nonneg _))
        (div_nonneg hs T.property.le)
    _ = _ := by rw [mul_one, Box.density, mul_assoc, div_mul_cancel₀ _ b.volume_pos.ne']

private theorem eventually_warmQuarterPoissonNormalization_at_length
    {ι : Type*} {dilute : Filter ι} (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) dilute (𝓝 β))
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hZ : ∀ᶠ i in dilute, ∀ᶠ box in thermodynamic (ρ i), 0 < interactionPartitionFunction box v (T i))
    {C gain δ : ℝ} (hC : 0 < C) (hBound : ∀ᶠ i in dilute, (densityDilationTemperature (hρ i) (T i)).val⁻¹ ≤ C)
    (hδ : 0 < δ) (n : ℕ) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in dilute, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ (D : Set (Torus b.side)) (strength : ℝ), 0 ≤ strength → strength ≤ gain / nominal ^ 2 →
        Real.exp (warmQuarterThermalNormalization b (v.densityDilation (hρ i)) τ D strength (ρ i) n -
          (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b τ (ρ i) n) ≤ δ := by
  let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
  let c := idealCycleCoefficient β n / (2 * (n + 1 : ℕ))
  let a := (δ ^ 2 / 4) * c / 3
  have hc : 0 < c := div_pos (idealCycleCoefficient_pos hβ n) (by positivity)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hNominal : ∀ᶠ nominal : ℝ in atTop, gain / nominal ^ 2 * C * 2 ≤ a := by
    have h := (((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))).const_mul
      gain).mul_const C).mul_const (2 : ℝ)
    have hRate : Tendsto (fun nominal : ℝ ↦ gain / nominal ^ 2 * C * 2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using h
    exact (hRate.eventually_lt_const ha).mono fun _ h ↦ h.le
  have hNativeTemp : Tendsto (fun i ↦ scaledInverseTemperature 1 (τ i)) dilute (𝓝 β) :=
    hTemp.congr fun i ↦ (warmQuarter_scaledInverseTemperature_densityDilation (hρ i) (T i)).symm
  have hCycle : Tendsto (fun i ↦ idealCycleCoefficient (scaledInverseTemperature 1 (τ i)) n)
      dilute (𝓝 (idealCycleCoefficient β n)) := by
    unfold idealCycleCoefficient
    exact (hNativeTemp.const_mul ((n : ℝ) + 1)).rpow_const (Or.inl (mul_pos (by positivity) hβ).ne')
  have hRate : Tendsto (fun i ↦ idealCycleCoefficient (scaledInverseTemperature 1 (τ i)) n *
      Real.exp (-(ρ i * (n + 1 : ℕ))) / (n + 1 : ℕ)) dilute (𝓝 (2 * c)) := by
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hρ₀.mul_const ((n + 1 : ℕ) : ℝ)).neg
    have hLimit : idealCycleCoefficient β n * Real.exp (-(0 * (n + 1 : ℕ))) / (n + 1 : ℕ) = 2 * c := by
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, c]
      ring
    simpa only [hLimit, Pi.mul_apply, Pi.neg_apply, Function.comp_apply] using
      (hCycle.mul hExp).div_const ((n + 1 : ℕ) : ℝ)
  have hMean := hRate.eventually_const_lt (show c < 2 * c by linarith only [hc])
  have hBulk := tendsto_canonicalTerminalPoissonPressureDefect_of_grandPartition v ρ hρ hρ₀ T ρ hρ₀ hρ
    hβ hTemp hThermal (n + 1) hZ (Eventually.of_forall fun i ↦ Eventually.of_forall fun box ↦
      (log_longProbe_idealMassivePartition_eq box (T i) (hρ i) (n + 1)).le)
  have hBulk' := (eventually_volumeThenDilute ρ).mp (hBulk.eventually_lt_const ha)
  filter_upwards [hNominal] with nominal hNom
  filter_upwards [hMean, hBulk', hBound] with i hiMean hiBulk hiBound
  have hVolume : Tendsto (fun box ↦ (scaledBox (hρ i) box).volume) (thermodynamic (ρ i)) atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i)))
  have hExp : Tendsto (fun box ↦ Real.exp (-(a * (scaledBox (hρ i) box).volume)))
      (thermodynamic (ρ i)) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos ha).mpr hVolume)
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    one_lt_two
  filter_upwards [hiBulk, hExp.eventually_lt_const hδ, hDensity] with box hbBulk hbExp hbDensity
  dsimp only
  intro D strength hs hStrength
  let b := scaledBox (hρ i) box
  have hDefect : Real.log (longProbe_idealMassivePartition b (τ i) (ρ i) (n + 1)).toReal +
      ρ i * b.particles - Real.log (interactionPartitionFunction b (v.densityDilation (hρ i)) (τ i)) ≤ a * b.volume := by
    rw [warmQuarter_logIdealMassivePartition_densityDilation box (T i) (hρ i) (hρ i),
      interactionPartitionFunction_densityDilation box v (T i) (hρ i)]
    change _ ≤ a * (scaledBox (hρ i) box).volume
    rw [scaledBox_volume, mul_comm box.volume (ρ i)]
    exact (div_lt_iff₀ (mul_pos (hρ i) box.volume_pos)).mp hbBulk |>.le
  have hField : strength / (τ i).val * ((b.particles : ℝ) *
      ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3)) ≤ a * b.volume := by
    refine (warmQuarter_fieldNormalization_le b (τ i) D hs).trans (mul_le_mul_of_nonneg_right ?_ b.volume_pos.le)
    rw [div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul hStrength hiBound (inv_nonneg.mpr (τ i).property.le)
      (hs.trans hStrength)) hbDensity.le (div_nonneg (Nat.cast_nonneg _) b.volume_pos.le)
      (mul_nonneg (hs.trans hStrength) hC.le)).trans hNom
  have hMean' : c * b.volume ≤ warmQuarterThermalPoissonMean b (τ i) (ρ i) n :=
    (mul_le_mul_of_nonneg_right hiMean.le b.volume_pos.le).trans (warmQuarter_poissonMean_ge b (τ i) (ρ i) n)
  have hDev := mul_le_mul_of_nonneg_left hMean' (div_nonneg (sq_nonneg δ) (by norm_num : (0 : ℝ) ≤ 4))
  have hCancel : (δ ^ 2 / 4) * (c * b.volume) = 3 * (a * b.volume) := by dsimp only [a]; ring
  rw [hCancel] at hDev
  apply (Real.exp_le_exp.mpr ?_).trans hbExp.le
  change warmQuarterThermalNormalization b (v.densityDilation (hρ i)) (τ i) D strength (ρ i) n -
    (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b (τ i) (ρ i) n ≤ -(a * b.volume)
  unfold warmQuarterThermalNormalization
  linarith only [hDefect, hField, hDev]

set_option maxHeartbeats 1800000 in
/-- For a fixed cutoff and loss tolerance, the Poisson concentration is
uniform over all probes with strength bounded by `gain / nominal²`.
The fugacity `ρ i` also makes the cutoff mass term tend to zero. -/
theorem eventually_warmQuarterPoissonNormalization
    {ι : Type*} {dilute : Filter ι} (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ dilute (𝓝 0)) {θ gain δ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) dilute (𝓝 θ))
    (P : ℕ) (hδ : 0 < δ) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in dilute, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let τ := densityDilationTemperature (hρ i) (T i)
      0 < interactionPartitionFunction b (v.densityDilation (hρ i)) τ ∧ ρ i * P ≤ δ ∧
      ∀ (D : Set (Torus b.side)) (strength : ℝ), 0 ≤ strength → strength ≤ gain / nominal ^ 2 →
        strength * ((P : ℝ) * τ.val⁻¹) ≤ δ ∧
        ∀ n < P, Real.exp (warmQuarterThermalNormalization b (v.densityDilation (hρ i)) τ D strength (ρ i) n -
          (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b τ (ρ i) n) ≤ δ := by
  let β := (4 * Real.pi) / (idealTemperature 1 * θ)
  let βNative := (idealTemperature 1 * θ)⁻¹
  let C := βNative + 1
  have hβ : 0 < β := by dsimp only [β]; exact div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hC : 0 < C := by dsimp only [C, βNative]; have := idealTemperature_pos one_pos; positivity
  have ⟨hNative, hTemp⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    rw [show zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) = θ ^ (3 / 2 : ℝ) from warmQuarter_thermalDensity_eq hθ]
    exact (Real.rpow_lt_one hθ.le hθ₁ (by norm_num : 0 < (3 / 2 : ℝ))).le
  have hBound : ∀ᶠ i in dilute, (densityDilationTemperature (hρ i) (T i)).val⁻¹ ≤ C :=
    (hNative.eventually_lt_const (lt_add_one βNative)).mono fun _ h ↦ h.le
  have hZ := eventually_positive_canonicalPartition_of_finiteThermalPressure v ρ hρ hρ₀ T hβ hTemp hThermal
  have hAll := Filter.eventually_all.2 (fun n : Fin P ↦
    eventually_warmQuarterPoissonNormalization_at_length v ρ T hρ hρ₀ hβ hTemp hThermal hZ (gain := gain)
      hC hBound hδ n.val)
  have hMass : ∀ᶠ i in dilute, ρ i * P ≤ δ := by
    have h : Tendsto (fun i ↦ ρ i * P) dilute (𝓝 0) := by simpa only [zero_mul] using hρ₀.mul_const (P : ℝ)
    exact (h.eventually_lt_const hδ).mono fun _ h ↦ h.le
  have hNominal : ∀ᶠ nominal : ℝ in atTop, gain / nominal ^ 2 * ((P : ℝ) * C) ≤ δ := by
    have h := ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))).const_mul
      gain).mul_const ((P : ℝ) * C)
    have hRate : Tendsto (fun nominal : ℝ ↦ gain / nominal ^ 2 * ((P : ℝ) * C)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using h
    exact (hRate.eventually_lt_const hδ).mono fun _ h ↦ h.le
  filter_upwards [hAll, hNominal] with nominal hnAll hnField
  filter_upwards [Filter.eventually_all.2 hnAll, hZ, hMass, hBound] with i hiAll hiZ hiMass hiBound
  filter_upwards [Filter.eventually_all.2 hiAll, hiZ] with box hbAll hbZ
  refine ⟨by rwa [interactionPartitionFunction_densityDilation], hiMass, fun D strength hs hStrength ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul hStrength (mul_le_mul_of_nonneg_left hiBound (Nat.cast_nonneg P))
      (mul_nonneg (Nat.cast_nonneg P) (inv_nonneg.mpr (densityDilationTemperature (hρ i) (T i)).property.le))
      (hs.trans hStrength)).trans hnField
  · exact fun n hn ↦ hbAll ⟨n, hn⟩ D strength hs hStrength

end
end BoseEinstein
