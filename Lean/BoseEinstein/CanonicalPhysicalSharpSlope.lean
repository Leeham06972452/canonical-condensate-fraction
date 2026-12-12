import BoseEinstein.CanonicalPhysicalSharpFreeEnergy
import BoseEinstein.CanonicalSharpGlobalStitch

/-! # The physical sharp free-energy expansion and supporting slope -/

namespace BoseEinstein

open Filter Set
open scoped Topology
open private canonicalNormalizedScatteringExcess_densityDilation from BoseEinstein.CanonicalAnnularEnergyInputs
open private densityLength_sq_rpow_negThreeHalves from BoseEinstein.CanonicalDensityDilationGeneral
open private tendsto_coldIdealDensity from BoseEinstein.CanonicalPhysicalColdLocalLimit

noncomputable section

private theorem originalScatteringExcess_mul_density
    {ι : Type*} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) {d : ℝ} (hd : 0 < d) (p : ι × Box) :
    canonicalOriginalScatteringExcess v ρ hρ T p = d ^ 2 *
      canonicalOriginalScatteringExcess v (fun i ↦ ρ i * d) (fun i ↦ mul_pos (hρ i) hd) T p := by
  let β := scaledInverseTemperature (ρ p.1) (T p.1)
  let V := p.2.volume
  let q := densityLength d
  let u := (ρ p.1) ^ (1 / 3 : ℝ) * v.scatteringLength
  let F := canonicalFreeEnergy p.2 v (T p.1)
  have hA := canonicalNormalizedScatteringExcess_densityDilation p.2 v (T p.1) (hρ p.1) u
  have hB := canonicalNormalizedScatteringExcess_densityDilation p.2 v (T p.1) (mul_pos (hρ p.1) hd)
    ((ρ p.1 * d) ^ (1 / 3 : ℝ) * v.scatteringLength)
  unfold canonicalOriginalScatteringExcess
  rw [hA, hB]
  have hF : F / (β * (T p.1).val * (scaledBox (hρ p.1) p.2).volume) =
      -(Real.log (interactionPartitionFunction p.2 v (T p.1)) / (β * (ρ p.1 * V))) := by
    dsimp only [F, V]
    rw [canonicalFreeEnergy, scaledBox_volume]
    field_simp [(T p.1).property.ne']
  rw [show scaledInverseTemperature (ρ p.1) (T p.1) = β from rfl, hF,
    rescaledCanonicalFreeEnergy_add_pressure_mul_density p.2 v (T p.1) (hρ p.1) hd]
  have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos (hρ p.1) _) v.scatteringLength_pos
  have hq : 0 < q := densityLength_pos hd
  have hU : (ρ p.1 * d) ^ (1 / 3 : ℝ) * v.scatteringLength = u / q := by
    rw [Real.mul_rpow (hρ p.1).le hd.le]
    dsimp only [u, q, densityLength]
    rw [Real.rpow_neg hd.le, div_inv_eq_mul, mul_right_comm]
  rw [hU]
  change (d / q ^ 2) * _ / u = d ^ 2 * (_ / (u / q))
  have hCoeff : d / q ^ 2 = d ^ 2 * q := by
    apply (div_eq_iff (pow_pos hq 2).ne').2
    rw [show d ^ 2 * q * q ^ 2 = d ^ 2 * q ^ 3 by ring, show q ^ 3 = d⁻¹ from densityLength_cube hd]
    field_simp [hd.ne']
  rw [hCoeff]
  field_simp [hu.ne', hq.ne']

private theorem tendsto_bulkScatteringExcess_at_offset_of_original
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) {d D J : ℝ} (hd : d ∈ Ioo 0 D)
    (hPack : ∀ᶠ i in l, CanonicalPacking (v.densityDilation (hρ i)) D)
    (hLimit : Tendsto (canonicalOriginalScatteringExcess v (fun i ↦ ρ i * d) (fun i ↦ mul_pos (hρ i) hd.1) T)
      (volumeThenDilute l (fun i ↦ ρ i * d)) (𝓝 J)) :
    Tendsto (fun i ↦
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let β := scaledInverseTemperature (ρ i) (T i)
      let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
      (rescaledKineticCoefficient * canonicalBulkFreeEnergy w τ d + idealContinuumLogPressure β / β) / u)
      l (𝓝 (d ^ 2 * J)) := by
  have hExcess : Tendsto (canonicalOriginalScatteringExcess v ρ hρ T)
      (volumeThenDilute l (fun i ↦ ρ i * d)) (𝓝 (d ^ 2 * J)) :=
    (hLimit.const_mul (d ^ 2)).congr fun p ↦ (originalScatteringExcess_mul_density v ρ hρ T hd.1 p).symm
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE := (eventually_volumeThenDilute (fun i ↦ ρ i * d)).1
    (Metric.tendsto_nhds.1 hExcess (ε / 2) (half_pos hε))
  filter_upwards [hPack, hE] with i hi hEi
  let w := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  let β := scaledInverseTemperature (ρ i) (T i)
  let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
  let G := (rescaledKineticCoefficient * canonicalBulkFreeEnergy w τ d + idealContinuumLogPressure β / β) / u
  have hVol := ((canonicalPacking_bulk_limits w τ hi).2 d hd).1
  have hVol' : Tendsto (fun B ↦ canonicalOriginalScatteringExcess v ρ hρ T (i, B))
      (thermodynamic (ρ i * d)) (𝓝 G) := by
    have h := ((hVol.const_mul rescaledKineticCoefficient).add_const
      (idealContinuumLogPressure β / β)).div_const u
    exact h.comp (map_scaledBox_thermodynamic_at_density (hρ i) d).le
  have := thermodynamic_neBot (mul_pos (hρ i) hd.1).le
  obtain ⟨B, hBF, hBJ⟩ := ((Metric.tendsto_nhds.1 hVol' (ε / 2) (half_pos hε)).and hEi).exists
  change dist G (d ^ 2 * J) < ε
  calc
    dist G (d ^ 2 * J) ≤ dist G (canonicalOriginalScatteringExcess v ρ hρ T (i, B)) +
        dist (canonicalOriginalScatteringExcess v ρ hρ T (i, B)) (d ^ 2 * J) := dist_triangle _ _ _
    _ < ε := by rw [dist_comm G]; linarith only [hBF, hBJ]

/-- The warm sharp bulk limit holds at any fixed density above saturation,
with normalization at the original reference density. -/
theorem tendsto_canonicalBulkScatteringExcess_at_density_warm
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    {βlim d : ℝ} (hβlim : 0 < βlim) (hd : 0 < d)
    (hWarm : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 βlim))
    (hBelow : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < d) :
    Tendsto (fun i ↦
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let β := scaledInverseTemperature (ρ i) (T i)
      let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
      (rescaledKineticCoefficient * canonicalBulkFreeEnergy w τ d + idealContinuumLogPressure β / β) / u)
      l (𝓝 (localScatteringPolynomial (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))) d)) := by
  let q := densityLength d
  let β' := βlim / q ^ 2
  let b := zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))
  let ρ' (i : ι) := ρ i * d
  have hρ' (i : ι) : 0 < ρ' i := mul_pos (hρ i) hd
  have hρ'₀ : Tendsto ρ' l (𝓝 0) := by simpa only [ρ', zero_mul] using hρ₀.mul_const d
  have hWarm' : Tendsto (fun i ↦ scaledInverseTemperature (ρ' i) (T i)) l (𝓝 β') := by
    exact (hWarm.div_const (q ^ 2)).congr fun i ↦
      (scaledInverseTemperature_mul_density (hρ i) hd (T i)).symm
  have hDensity : zetaThreeHalves * β' ^ (-(3 / 2 : ℝ)) = b / d := by
    dsimp only [β', b, q]
    rw [Real.div_rpow hβlim.le (sq_nonneg _), densityLength_sq_rpow_negThreeHalves hd, mul_div_assoc]
  have hBelow' : zetaThreeHalves * β' ^ (-(3 / 2 : ℝ)) < 1 := by
    rw [hDensity]
    exact (div_lt_one hd).2 hBelow
  have hLimit := tendsto_canonicalOriginalScatteringExcess_warm v ρ' hρ' T hρ'₀
    (div_pos hβlim (pow_pos (densityLength_pos hd) 2)) hWarm' hBelow'
  rw [hDensity] at hLimit
  have hPack := eventually_canonicalPacking_densityDilation v ρ hρ hρ₀ (d + 1)
  have h := tendsto_bulkScatteringExcess_at_offset_of_original v ρ hρ T
    (show d ∈ Ioo 0 (d + 1) from ⟨hd, lt_add_one d⟩) hPack hLimit
  rwa [show d ^ 2 * localScatteringPolynomial (b / d) 1 = localScatteringPolynomial b d by
    unfold localScatteringPolynomial
    field_simp [hd.ne']] at h

/-- In the cold dilute limit the same expansion holds at each positive
fixed density, with zero thermal density in the scattering polynomial. -/
theorem tendsto_canonicalBulkScatteringExcess_at_density_cold
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (hCold : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l atTop) :
    Tendsto (fun i ↦
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let β := scaledInverseTemperature (ρ i) (T i)
      let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
      (rescaledKineticCoefficient * canonicalBulkFreeEnergy w τ d + idealContinuumLogPressure β / β) / u)
      l (𝓝 (localScatteringPolynomial 0 d)) := by
  let q := densityLength d
  let ρ' (i : ι) := ρ i * d
  have hρ' (i : ι) : 0 < ρ' i := mul_pos (hρ i) hd
  have hρ'₀ : Tendsto ρ' l (𝓝 0) := by simpa only [ρ', zero_mul] using hρ₀.mul_const d
  have hCold' : Tendsto (fun i ↦ scaledInverseTemperature (ρ' i) (T i)) l atTop := by
    refine (hCold.atTop_mul_const (inv_pos.mpr (pow_pos (densityLength_pos hd) 2))).congr fun i ↦ ?_
    rw [scaledInverseTemperature_mul_density (hρ i) hd (T i), div_eq_mul_inv]
  have hLimit := tendsto_canonicalOriginalScatteringExcess_cold v ρ' hρ' T hρ'₀ hCold'
  have hPack := eventually_canonicalPacking_densityDilation v ρ hρ hρ₀ (d + 1)
  have h := tendsto_bulkScatteringExcess_at_offset_of_original v ρ hρ T
    (show d ∈ Ioo 0 (d + 1) from ⟨hd, lt_add_one d⟩) hPack hLimit
  rwa [show d ^ 2 * localScatteringPolynomial 0 1 = localScatteringPolynomial 0 d by
    unfold localScatteringPolynomial
    ring] at h

private theorem tendsto_scaled_densityDilation_deriv_of_sharp_expansion
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (hBelow : b₀ < 1)
    (hb : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)))
      l (𝓝 b₀))
    (hSharp : ∀ d : ℝ, 0 < d → b₀ < d →
      Tendsto (fun i ↦
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let β := scaledInverseTemperature (ρ i) (T i)
        let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
        (rescaledKineticCoefficient * canonicalBulkFreeEnergy w τ d + idealContinuumLogPressure β / β) / u)
        l (𝓝 (localScatteringPolynomial b₀ d))) :
    Tendsto (fun i ↦
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
      rescaledKineticCoefficient * deriv (canonicalBulkFreeEnergy w τ) 1 / u)
      l (𝓝 (2 * (1 + b₀))) := by
  let c := rescaledKineticCoefficient
  let η := (1 - b₀) / 2
  let w (i : ι) := v.densityDilation (hρ i)
  let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let u (i : ι) := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
  let P (i : ι) := (idealContinuumLogPressure (β i) / β i) / c
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hu (i : ι) : 0 < u i := mul_pos (Real.rpow_pos_of_pos (hρ i) _) v.scatteringLength_pos
  have hη : 0 < η := half_pos (sub_pos.mpr hBelow)
  have hη₁ : η ≤ 1 := by dsimp only [η]; linarith only [hb₀]
  have hPack := eventually_canonicalPacking_densityDilation v ρ hρ hρ₀ 2
  have hDerivative := tendsto_scaled_canonicalBulkFreeEnergy_deriv_of_fixed_offsets
    (u := fun i ↦ u i / c) (P := P) (d := fun _ ↦ 1) (v := w) (T := τ)
    hη hη₁ (show 1 + η ≤ 2 by linarith only [hη₁]) (Eventually.of_forall fun i ↦ div_pos (hu i) hc)
    hb tendsto_const_nhds hPack (fun t ht ↦ ?_)
  · refine hDerivative.congr fun i ↦ ?_
    change deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1 / (u i / c) =
      c * deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1 / u i
    field_simp [(hu i).ne', hc.ne']
  · have ht' : b₀ < 1 + t := by
      have hLo := ht.1
      dsimp only [η] at hLo
      linarith only [hLo, hBelow]
    refine (hSharp (1 + t) (hb₀.trans_lt ht') ht').congr fun i ↦ ?_
    change (c * canonicalBulkFreeEnergy (w i) (τ i) (1 + t) + idealContinuumLogPressure (β i) / β i) / u i =
      (canonicalBulkFreeEnergy (w i) (τ i) (1 + t) + (idealContinuumLogPressure (β i) / β i) / c) / (u i / c)
    field_simp [(hu i).ne', hc.ne']

/-- The actual canonical chemical potential has the manuscript's sharp
warm expansion at reference density one in the density-dilated units. -/
theorem tendsto_scaled_densityDilation_canonicalBulkFreeEnergy_deriv_warm
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    {βlim : ℝ} (hβlim : 0 < βlim)
    (hWarm : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 βlim))
    (hBelow : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < 1) :
    Tendsto (fun i ↦ rescaledKineticCoefficient *
      deriv (canonicalBulkFreeEnergy (v.densityDilation (hρ i)) (densityDilationTemperature (hρ i) (T i))) 1 /
      ((ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength))
      l (𝓝 (2 * (1 + zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))))) := by
  refine tendsto_scaled_densityDilation_deriv_of_sharp_expansion v ρ hρ T hρ₀
    (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβlim.le _)) hBelow ?_ ?_
  · exact (((Real.continuousAt_rpow_const βlim (-(3 / 2 : ℝ)) (Or.inl hβlim.ne')).tendsto.comp hWarm).const_mul _)
  · exact fun _ hd hBelow' ↦ tendsto_canonicalBulkScatteringExcess_at_density_warm v ρ hρ T hρ₀
      hβlim hd hWarm hBelow'

/-- At zero limiting reduced temperature the leading chemical potential in
the density-dilated units is twice the scattering length. -/
theorem tendsto_scaled_densityDilation_canonicalBulkFreeEnergy_deriv_cold
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    (hCold : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l atTop) :
    Tendsto (fun i ↦ rescaledKineticCoefficient *
      deriv (canonicalBulkFreeEnergy (v.densityDilation (hρ i)) (densityDilationTemperature (hρ i) (T i))) 1 /
      ((ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength))
      l (𝓝 2) := by
  simpa only [add_zero, mul_one] using
    tendsto_scaled_densityDilation_deriv_of_sharp_expansion v ρ hρ T hρ₀ le_rfl zero_lt_one
      (tendsto_coldIdealDensity hCold) (fun _ hd _ ↦
        tendsto_canonicalBulkScatteringExcess_at_density_cold v ρ hρ T hρ₀ hd hCold)

end
end BoseEinstein
