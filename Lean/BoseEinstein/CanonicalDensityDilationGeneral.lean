import BoseEinstein.TrialUpperDensityDilation
import BoseEinstein.IdealAnnulusColdPressure

/-! Canonical density dilation with an independent target density. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

theorem canonicalDilationBox_volume (B : Box) (s : SideLength) :
    (canonicalDilationBox B s).volume = s.val ^ 3 * B.volume := by
  exact mul_pow _ _ _

theorem canonicalDilationBox_density_eq (B : Box) (s : SideLength) :
    (canonicalDilationBox B s).density = B.density / s.val ^ 3 := by
  rw [Box.density, canonicalDilationBox_volume, Box.density, div_div, mul_comm]

theorem tendsto_canonicalDilationBox (s : SideLength) (d : ℝ) :
    Tendsto (fun B ↦ canonicalDilationBox B s) (thermodynamic d)
      (thermodynamic (d / s.val ^ 3)) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
  · exact (tendsto_const_mul_atTop_of_pos s.property).2 (tendsto_side_thermodynamic d)
  · simpa only [Function.comp_def, canonicalDilationBox_density_eq] using
      (tendsto_density_thermodynamic d).div_const (s.val ^ 3)

theorem map_canonicalDilationBox_thermodynamic (s : SideLength) (d : ℝ) :
    Filter.map (fun B ↦ canonicalDilationBox B s) (thermodynamic d) =
      thermodynamic (d / s.val ^ 3) := by
  let si : SideLength := ⟨s.val⁻¹, inv_pos.2 s.property⟩
  have hDensity : d / s.val ^ 3 / si.val ^ 3 = d := by
    simp only [si, inv_pow, div_inv_eq_mul]
    exact div_mul_cancel₀ _ (pow_ne_zero _ s.property.ne')
  have hInv : (fun B ↦ canonicalDilationBox B s) ∘ (fun B ↦ canonicalDilationBox B si) = id := by
    funext B
    cases B with
    | mk n L =>
      apply congrArg (Box.mk n)
      apply Subtype.ext
      change s.val * (s.val⁻¹ * L.val) = L.val
      rw [← mul_assoc, mul_inv_cancel₀ s.property.ne', one_mul]
  have hi := tendsto_canonicalDilationBox si (d / s.val ^ 3)
  rw [hDensity] at hi
  refine le_antisymm (tendsto_canonicalDilationBox s d) ?_
  have h := Filter.map_mono (m := fun B ↦ canonicalDilationBox B s) hi
  rw [Filter.map_map, hInv, Filter.map_id] at h
  exact h

/-- Density units based on `ρ` take a physical density of `ρ * d` to `d`. -/
theorem map_scaledBox_thermodynamic_at_density {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ) :
    Filter.map (scaledBox hρ) (thermodynamic (ρ * d)) = thermodynamic d := by
  have h := map_canonicalDilationBox_thermodynamic (densityDilationScale hρ) (ρ * d)
  simp only [canonicalDilationBox_density] at h
  simpa only [densityDilationScale, inv_pow, densityLength_cube hρ, inv_inv,
    mul_div_cancel_left₀ _ hρ.ne'] using h

private theorem densityDilationScale_cube {ρ : ℝ} (hρ : 0 < ρ) :
    (densityDilationScale hρ).val ^ 3 = ρ := by
  simp only [densityDilationScale, inv_pow, densityLength_cube hρ, inv_inv]

theorem interactionPartitionFunction_densityDilation (B : Box) (v : Interaction)
    (T : Temperature) {ρ : ℝ} (hρ : 0 < ρ) :
    interactionPartitionFunction (scaledBox hρ B) (v.densityDilation hρ)
      (densityDilationTemperature hρ T) = interactionPartitionFunction B v T := by
  let s := densityDilationScale hρ
  let A := canonicalKineticDilationAmplitude s
  have hT : densityDilationTemperature hρ T = ⟨A.val * T.val, mul_pos A.property T.property⟩ :=
    Subtype.ext (densityDilationTemperature_val hρ T)
  rw [← canonicalDilationBox_density B hρ, hT]
  exact interactionPartitionFunction_canonicalDilation B v T s

/-- The actual canonical logarithmic pressure in the manuscript's energy and volume units. -/
theorem canonicalSpecificFreeEnergy_densityDilation_eq_neg_logPressure (B : Box)
    (v : Interaction) (T : Temperature) {ρ : ℝ} (hρ : 0 < ρ) :
    rescaledKineticCoefficient * canonicalSpecificFreeEnergy (scaledBox hρ B)
      (v.densityDilation hρ) (densityDilationTemperature hρ T) =
    -(Real.log (interactionPartitionFunction B v T) /
      (scaledInverseTemperature ρ T * (ρ * B.volume))) := by
  rw [canonicalSpecificFreeEnergy_densityDilation, canonicalFreeEnergy, scaledBox_volume,
    mul_comm B.volume ρ]
  field_simp [T.property.ne']

theorem canonicalSpecificFreeEnergy_densityDilation_eq (B : Box) (v : Interaction)
    (T : Temperature) {ρ : ℝ} (hρ : 0 < ρ) :
    canonicalSpecificFreeEnergy (scaledBox hρ B) (v.densityDilation hρ)
      (densityDilationTemperature hρ T) =
    (densityDilationScale hρ).val⁻¹ ^ 5 * canonicalSpecificFreeEnergy B v T := by
  let s := densityDilationScale hρ
  let A := canonicalKineticDilationAmplitude s
  have hT : densityDilationTemperature hρ T = ⟨A.val * T.val, mul_pos A.property T.property⟩ :=
    Subtype.ext (densityDilationTemperature_val hρ T)
  rw [← canonicalDilationBox_density B hρ, hT, canonicalSpecificFreeEnergy,
    show v.densityDilation hρ = v.canonicalDilation s A from rfl,
    canonicalFreeEnergy_canonicalDilation B v T s, canonicalDilationBox_volume]
  change (s.val ^ 2)⁻¹ * canonicalFreeEnergy B v T / (s.val ^ 3 * B.volume) =
    s.val⁻¹ ^ 5 * (canonicalFreeEnergy B v T / B.volume)
  rw [← inv_pow]
  field_simp [s.property.ne', B.volume_pos.ne']

theorem canonicalAdjacentFreeEnergy_densityDilation (B : Box) (v : Interaction)
    (T : Temperature) {ρ : ℝ} (hρ : 0 < ρ) :
    canonicalAdjacentFreeEnergy (scaledBox hρ B) (v.densityDilation hρ)
      (densityDilationTemperature hρ T) =
    (canonicalKineticDilationAmplitude (densityDilationScale hρ)).val *
      canonicalAdjacentFreeEnergy B v T := by
  let s := densityDilationScale hρ
  let A := canonicalKineticDilationAmplitude s
  have hT : densityDilationTemperature hρ T = ⟨A.val * T.val, mul_pos A.property T.property⟩ :=
    Subtype.ext (densityDilationTemperature_val hρ T)
  rw [← canonicalDilationBox_density B hρ, hT]
  change canonicalFreeEnergy (canonicalDilationBox B s) (v.canonicalDilation s A) _ -
    canonicalFreeEnergy (canonicalDilationBox (B.withParticles (B.particles - 1)) s)
      (v.canonicalDilation s A) _ = A.val * _
  rw [canonicalFreeEnergy_canonicalDilation B v T s,
    canonicalFreeEnergy_canonicalDilation (B.withParticles (B.particles - 1)) v T s, ← mul_sub]
  rfl

theorem canonicalPacking_densityDilation {v : Interaction} {ρ D : ℝ} (hρ : 0 < ρ) :
    CanonicalPacking (v.densityDilation hρ) D ↔ CanonicalPacking v (ρ * D) := by
  let s := densityDilationScale hρ
  have hs : s.val ^ 3 = ρ := densityDilationScale_cube hρ
  cases v with
  | bounded w =>
    change (∃ r : ℝ, s.val * w.range < r ∧ 54 * r ^ 3 * D ≤ 1) ↔
      ∃ r : ℝ, w.range < r ∧ 54 * r ^ 3 * (ρ * D) ≤ 1
    constructor
    · rintro ⟨r, hr, hp⟩
      refine ⟨r / s.val, (lt_div_iff₀ s.property).2 (by simpa only [mul_comm] using hr), ?_⟩
      rw [div_pow, ← hs]
      calc
        _ = 54 * r ^ 3 * D := by field_simp [s.property.ne']
        _ ≤ 1 := hp
    · rintro ⟨r, hr, hp⟩
      refine ⟨s.val * r, mul_lt_mul_of_pos_left hr s.property, ?_⟩
      calc
        _ = 54 * r ^ 3 * (ρ * D) := by rw [mul_pow, hs]; ring
        _ ≤ 1 := hp
  | hardSphere a =>
    change 8 * D * (20 * (s.val * a.val)) ^ 3 ≤ 1 ↔ 8 * (ρ * D) * (20 * a.val) ^ 3 ≤ 1
    rw [show 20 * (s.val * a.val) = s.val * (20 * a.val) by ring, mul_pow, hs]
    rw [show 8 * D * (ρ * (20 * a.val) ^ 3) = 8 * (ρ * D) * (20 * a.val) ^ 3 by ring]

/-- The thermodynamic free energy and its density derivative have the exact physical scaling. -/
theorem canonicalBulkFreeEnergy_densityDilation {v : Interaction} (T : Temperature)
    {ρ d D : ℝ} (hρ : 0 < ρ) (hd : d ∈ Ioo 0 D)
    (hp : CanonicalPacking (v.densityDilation hρ) D) :
    canonicalBulkFreeEnergy (v.densityDilation hρ) (densityDilationTemperature hρ T) d =
      (densityDilationScale hρ).val⁻¹ ^ 5 * canonicalBulkFreeEnergy v T (ρ * d) ∧
    deriv (canonicalBulkFreeEnergy (v.densityDilation hρ) (densityDilationTemperature hρ T)) d =
      (canonicalKineticDilationAmplitude (densityDilationScale hρ)).val *
        deriv (canonicalBulkFreeEnergy v T) (ρ * d) := by
  let w := v.densityDilation hρ
  let S := densityDilationTemperature hρ T
  have hPhys : ρ * d ∈ Ioo 0 (ρ * D) :=
    ⟨mul_pos hρ hd.1, mul_lt_mul_of_pos_left hd.2 hρ⟩
  let _ := thermodynamic_neBot (mul_pos hρ hd.1).le
  have hP := (canonicalPacking_bulk_limits v T ((canonicalPacking_densityDilation hρ).1 hp)).2 _ hPhys
  have hS := (canonicalPacking_bulk_limits w S hp).2 d hd
  have hMap : Tendsto (scaledBox hρ) (thermodynamic (ρ * d)) (thermodynamic d) :=
    (map_scaledBox_thermodynamic_at_density hρ d).le
  constructor
  · refine tendsto_nhds_unique (hS.1.comp hMap) ?_
    refine (hP.1.const_mul _).congr fun B ↦ ?_
    exact (canonicalSpecificFreeEnergy_densityDilation_eq B v T hρ).symm
  · refine tendsto_nhds_unique (hS.2.2.comp hMap) ?_
    refine (hP.2.2.const_mul _).congr fun B ↦ ?_
    exact (canonicalAdjacentFreeEnergy_densityDilation B v T hρ).symm

private theorem densityLength_mul {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) :
    densityLength (ρ * d) = densityLength ρ * densityLength d :=
  Real.mul_rpow hρ.le hd.le

theorem scaledInverseTemperature_mul_density {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    (T : Temperature) :
    scaledInverseTemperature (ρ * d) T = scaledInverseTemperature ρ T / densityLength d ^ 2 := by
  unfold scaledInverseTemperature
  rw [densityLength_mul hρ hd, mul_pow, div_div]
  ring_nf

private theorem densityLength_sq_rpow_negThreeHalves {d : ℝ} (hd : 0 < d) :
    (densityLength d ^ 2) ^ (-(3 / 2 : ℝ)) = d := by
  rw [densityLength, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hd.le _),
    ← Real.rpow_mul hd.le]
  norm_num

theorem idealContinuumLogPressure_mul_density {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    (T : Temperature) :
    idealContinuumLogPressure (scaledInverseTemperature (ρ * d) T) =
      idealContinuumLogPressure (scaledInverseTemperature ρ T) / d := by
  rw [scaledInverseTemperature_mul_density hρ hd, idealContinuumLogPressure,
    idealContinuumLogPressure, Real.div_rpow (scaledInverseTemperature_pos hρ T).le (sq_nonneg _),
    densityLength_sq_rpow_negThreeHalves hd]
  ring

theorem scaledIdealDensity_mul_density {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    (T : Temperature) :
    zetaThreeHalves * scaledInverseTemperature (ρ * d) T ^ (-(3 / 2 : ℝ)) =
      (zetaThreeHalves * scaledInverseTemperature ρ T ^ (-(3 / 2 : ℝ))) / d := by
  rw [scaledInverseTemperature_mul_density hρ hd,
    Real.div_rpow (scaledInverseTemperature_pos hρ T).le (sq_nonneg _),
    densityLength_sq_rpow_negThreeHalves hd, mul_div_assoc]

theorem rescaledCanonicalFreeEnergy_add_pressure_mul_density (B : Box)
    (v : Interaction) (T : Temperature) {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) :
    let β := scaledInverseTemperature ρ T
    let β' := scaledInverseTemperature (ρ * d) T
    (-(Real.log (interactionPartitionFunction B v T) / (β * (ρ * B.volume))) +
      idealContinuumLogPressure β / β =
      (d / densityLength d ^ 2) *
        (canonicalFreeEnergy B v T / (β' * T.val * (scaledBox (mul_pos hρ hd) B).volume) +
          idealContinuumLogPressure β' / β')) := by
  dsimp only
  rw [idealContinuumLogPressure_mul_density hρ hd, scaledInverseTemperature_mul_density hρ hd,
    scaledBox_volume, canonicalFreeEnergy]
  field_simp [(densityLength_pos hd).ne', hρ.ne', hd.ne', T.property.ne',
    (scaledInverseTemperature_pos hρ T).ne', B.volume_pos.ne']

private theorem tendsto_densityLength_sq {ι : Type*} {l : Filter ι} {d : ι → ℝ} {d₀ : ℝ}
    (hd : Tendsto d l (𝓝 d₀)) (hd₀ : 0 < d₀) :
    Tendsto (fun i ↦ densityLength (d i) ^ 2) l (𝓝 (densityLength d₀ ^ 2)) :=
  (hd.rpow_const (Or.inl hd₀.ne')).pow 2

set_option maxHeartbeats 1400000 in
/-- The original canonical pressure matches the ideal pressure to leading order at warm positive targets. -/
theorem eventually_rescaled_canonicalFreeEnergy_add_idealPressure_at_density
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ d : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hdPos : ∀ i, 0 < d i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (T : ι → Temperature) {β₀ d₀ : ℝ} (hβ₀ : 0 < β₀) (hd₀ : 0 < d₀)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    (hd : Tendsto d l (𝓝 d₀)) (hCritical : zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) ≤ d₀) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ B in thermodynamic (ρ i * d i),
      let β := scaledInverseTemperature (ρ i) (T i)
      |-(Real.log (interactionPartitionFunction B v (T i)) / (β * (ρ i * B.volume))) +
        idealContinuumLogPressure β / β| < ε := by
  intro ε hε
  let p (i : ι) := ρ i * d i
  have hp (i : ι) : 0 < p i := mul_pos (hρ i) (hdPos i)
  have hp₀ : Tendsto p l (𝓝 0) := by simpa only [zero_mul] using hρ₀.mul hd
  have hℓ := tendsto_densityLength_sq hd hd₀
  have hℓ₀ : 0 < densityLength d₀ ^ 2 := pow_pos (densityLength_pos hd₀) 2
  have hβ' : Tendsto (fun i ↦ scaledInverseTemperature (p i) (T i)) l
      (𝓝 (β₀ / densityLength d₀ ^ 2)) :=
    (hβ.div hℓ hℓ₀.ne').congr fun i ↦ (scaledInverseTemperature_mul_density (hρ i) (hdPos i) (T i)).symm
  have hCrit : zetaThreeHalves * (β₀ / densityLength d₀ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    rw [Real.div_rpow hβ₀.le (sq_nonneg _), densityLength_sq_rpow_negThreeHalves hd₀,
      ← mul_div_assoc, div_le_one hd₀]
    exact hCritical
  let C := d₀ / densityLength d₀ ^ 2 + 1
  have hC : 0 < C := add_pos (div_pos hd₀ hℓ₀) zero_lt_one
  have hFac := (tendsto_order.1 (hd.div hℓ hℓ₀.ne')).2 C (lt_add_one _)
  have hWarm := eventually_rescaled_canonicalFreeEnergy_add_idealPressure_at_critical v p hp hp₀ T
    (div_pos hβ₀ hℓ₀) hβ' hCrit (ε / C) (div_pos hε hC)
  filter_upwards [hWarm, hFac] with i hi hfi
  filter_upwards [hi] with B hB
  dsimp only
  rw [rescaledCanonicalFreeEnergy_add_pressure_mul_density B v (T i) (hρ i) (hdPos i), abs_mul,
    abs_of_pos (div_pos (hdPos i) (pow_pos (densityLength_pos (hdPos i)) 2))]
  exact ((mul_le_mul_of_nonneg_right hfi.le (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hB hC)).trans_eq (by field_simp [hC.ne'])

set_option maxHeartbeats 1400000 in
/-- The cold pressure lower bound holds at every positive limiting target in the reference density units. -/
theorem eventually_coldInteractingPressure_ge_ideal_at_density
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ d : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hdPos : ∀ i, 0 < d i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (T : ι → Temperature) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hCold : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l atTop)
    (hd : Tendsto d l (𝓝 d₀)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ B in thermodynamic (ρ i * d i),
      let β := scaledInverseTemperature (ρ i) (T i)
      idealContinuumLogPressure β / β ≤ Real.log (interactionPartitionFunction B v (T i)) /
        (β * (ρ i * B.volume)) + ε := by
  intro ε hε
  let p (i : ι) := ρ i * d i
  have hp (i : ι) : 0 < p i := mul_pos (hρ i) (hdPos i)
  have hp₀ : Tendsto p l (𝓝 0) := by simpa only [zero_mul] using hρ₀.mul hd
  have hℓ := tendsto_densityLength_sq hd hd₀
  have hℓ₀ : 0 < densityLength d₀ ^ 2 := pow_pos (densityLength_pos hd₀) 2
  have hCold' : Tendsto (fun i ↦ scaledInverseTemperature (p i) (T i)) l atTop := by
    refine (hCold.atTop_mul_pos (inv_pos.2 hℓ₀) (hℓ.inv₀ hℓ₀.ne')).congr fun i ↦ ?_
    rw [scaledInverseTemperature_mul_density (hρ i) (hdPos i), div_eq_mul_inv]
  let C := d₀ / densityLength d₀ ^ 2 + 1
  have hC : 0 < C := add_pos (div_pos hd₀ hℓ₀) zero_lt_one
  have hFac := (tendsto_order.1 (hd.div hℓ hℓ₀.ne')).2 C (lt_add_one _)
  have hLeading := eventually_coldInteractingPressure_ge_ideal v p hp hp₀ T hCold' (ε / C) (div_pos hε hC)
  filter_upwards [hLeading, hFac] with i hi hfi
  filter_upwards [hi] with B hB
  let β := scaledInverseTemperature (ρ i) (T i)
  let β' := scaledInverseTemperature (p i) (T i)
  let V' := (scaledBox (hp i) B).volume
  let Z := interactionPartitionFunction B v (T i)
  have hScale : canonicalFreeEnergy B v (T i) / (β' * (T i).val * V') =
      -(Real.log Z / (β' * V')) := by
    change -(T i).val * Real.log Z / (β' * (T i).val * V') = _
    field_simp [(T i).property.ne']
  have hBound : canonicalFreeEnergy B v (T i) / (β' * (T i).val * V') +
      idealContinuumLogPressure β' / β' ≤ ε / C := by
    change idealContinuumLogPressure β' / β' ≤ Real.log Z / (β' * V') + ε / C at hB
    rw [hScale]
    linarith only [hB]
  change idealContinuumLogPressure β / β ≤ Real.log Z / (β * (ρ i * B.volume)) + ε
  rw [show (idealContinuumLogPressure β / β ≤ Real.log Z / (β * (ρ i * B.volume)) + ε) ↔
    -(Real.log Z / (β * (ρ i * B.volume))) + idealContinuumLogPressure β / β ≤ ε by constructor <;> intro h <;> linarith only [h]]
  rw [rescaledCanonicalFreeEnergy_add_pressure_mul_density B v (T i) (hρ i) (hdPos i)]
  exact ((mul_le_mul_of_nonneg_left hBound (div_nonneg (hdPos i).le (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hfi.le (div_nonneg hε.le hC.le))).trans_eq (by field_simp [hC.ne'])

set_option maxHeartbeats 1500000 in
/-- The sharp physical canonical upper bound at the target `ρ i * d i`, in the units based on `ρ i`. -/
theorem eventually_trialUpper_original_canonicalFreeEnergy_at_density_le {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ d : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ b₀ d₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (hd : Tendsto d l (𝓝 d₀)) (hd₀ : 0 < d₀) (hGap : b₀ < d₀) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ B in thermodynamic (ρ i * d i),
      let β := scaledInverseTemperature (ρ i) (T i)
      let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      (-(Real.log (interactionPartitionFunction B v (T i)) / (β * (ρ i * B.volume))) +
        idealContinuumLogPressure β / β) / u ≤ localScatteringPolynomial b (d i) + ε := by
  intro ε hε
  let w (i : ι) := v.densityDilation (hρ i)
  let S (i : ι) := densityDilationTemperature (hρ i) (T i)
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let b (i : ι) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
  let u (i : ι) := (w i).scatteringLength
  let c := rescaledKineticCoefficient
  let P (i : ι) := idealContinuumLogPressure (β i) / β i
  let Rmax := confinementRange v / v.scatteringLength
  let D := d₀ + 1
  have huEq (i : ι) : u i = (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength :=
    v.scatteringLength_densityDilation (hρ i)
  have hu : Tendsto u l (𝓝 0) := by
    rw [show u = fun i ↦ (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength from funext huEq]
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have huPos (i : ι) : 0 < u i := (w i).scatteringLength_pos
  have hRange : ∀ᶠ i in l, confinementRange (w i) ≤ Rmax * u i := Eventually.of_forall fun i ↦ by
    change confinementRange (v.densityDilation (hρ i)) ≤ Rmax * (v.densityDilation (hρ i)).scatteringLength
    rw [confinementRange_densityDilation, Interaction.densityDilation,
      Interaction.scatteringLength_canonicalKineticDilation]
    dsimp only [Rmax]
    exact le_of_eq (by field_simp [v.scatteringLength_pos.ne'])
  have hη : 0 < (d₀ - b₀) / 2 := half_pos (sub_pos.2 hGap)
  have hBulk := eventually_trialUpper_canonicalBulkFreeEnergy_le w β d
    (fun i ↦ scaledInverseTemperature_pos (hρ i) (T i)) hβ₀ hβ hu (Eventually.of_forall huPos)
    hRange hb hd hd₀ hη (half_lt_self (sub_pos.2 hGap)).le (half_pos hε)
  have hPack := eventually_canonicalPacking_of_scatteringRange w (D := D) hu hRange
  have hD : ∀ᶠ i in l, d i ∈ Ioo 0 D := hd.eventually (Ioo_mem_nhds hd₀ (lt_add_one _))
  filter_upwards [hBulk, hPack, hD] with i hi hp hdi
  let F := canonicalBulkFreeEnergy (w i) (S i) (d i)
  let G (B : Box) := (c * canonicalSpecificFreeEnergy B (w i) (S i) + P i) / u i
  have hThermo : Tendsto G (thermodynamic (d i)) (𝓝 ((c * F + P i) / u i)) :=
    ((((canonicalPacking_bulk_limits (w i) (S i) hp).2 (d i) hdi).1.const_mul c).add_const _).div_const _
  have hNear : ∀ᶠ B in thermodynamic (d i), G B < localScatteringPolynomial (b i) (d i) + ε :=
    (tendsto_order.1 hThermo).2 _ (hi.trans_lt (by linarith only [hε]))
  have hMap : Tendsto (scaledBox (hρ i)) (thermodynamic (ρ i * d i)) (thermodynamic (d i)) :=
    (map_scaledBox_thermodynamic_at_density (hρ i) (d i)).le
  filter_upwards [hMap.eventually hNear] with B hB
  change G (scaledBox (hρ i) B) < _ at hB
  dsimp only [G] at hB
  rw [canonicalSpecificFreeEnergy_densityDilation_eq_neg_logPressure, huEq] at hB
  exact hB.le

end
end BoseEinstein
