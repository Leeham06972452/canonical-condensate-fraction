import BoseEinstein.ColdNativeTerminalDiameter
import BoseEinstein.CanonicalPhysicalRemovalSupportingLine
import BoseEinstein.BelowCriticalColdSubperiod

/-! The cold terminal diameter estimate in the ordered physical limits. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The hard-sphere diameter component of the cold subperiod path bounds
holds on every actual rounded mesh in the stated order of limits. -/
theorem eventually_canonicalSubperiodTerminalTrimmedDiameterCost_cold_on_roundedMeshes
    (a : {a : ℝ // 0 < a}) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ε : ℝ} (hε : 0 < ε) (coarseMultiplier : ℝ := 4) :
    ∃ threshold > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) threshold,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let v := Interaction.hardSphere a
        let b := scaledBox (hρ i) box
        let f := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength v (hρ i)
        ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
          let m := mesh.siteCount
          let R := torusMeshWidth b.side m
          let r := t₀ * R ^ 2
          let l := τ.val⁻¹ / 2 - r
          ∀ hr : 0 < r, ∀ {n : ℕ}, 0 < n →
            let w := t₀ ^ (1 / 4 : ℝ)
            let width := torusTerminalCubeWidth b.side m n w
            (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 → 2 * width ≤ t₀ ^ 2 * R →
            ∀ (site : Child m) (cell : Child n), canonicalSubperiodTerminalTrimmedDiameterCost
              b f τ l hr R w (torusTerminalCube b.side site w cell) ≤ ε := by
  let v := Interaction.hardSphere a
  let f (i : ℕ) := v.densityDilation (hρ i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let u (i : ℕ) := (f i).scatteringLength
  let a' (i : ℕ) : {a : ℝ // 0 < a} := ⟨u i, Interaction.scatteringLength_pos (f i)⟩
  have hf (i : ℕ) : f i = Interaction.hardSphere (a' i) := rfl
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, f, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hβ : Tendsto (fun i ↦ (τ i).val⁻¹) atTop atTop :=
    tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    (le_refl (0 : ℝ)) zero_lt_one hCold
  have hDilute : ∀ᶠ i in atTop, 8 * 2 * (20 * u i) ^ 3 ≤ (1 : ℝ) := by
    filter_upwards [hu.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 100)] with i hi
    calc
      _ ≤ 8 * 2 * (20 * (1 / 100 : ℝ)) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (a' i).property.le)
          (mul_le_mul_of_nonneg_left hi.le (by norm_num)) 3
      _ ≤ _ := by norm_num
  obtain ⟨threshold, hThreshold, hMesh⟩ := exists_canonicalSubperiodTerminalTrimmedDiameterCost_le_on_mesh hε
  refine ⟨threshold, hThreshold, fun t₀ ht ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with nominal hNominal
  let RMax := (base : ℝ) * nominal
  let rMax := t₀ * RMax ^ 2
  have hRMax : 0 < RMax := mul_pos (Nat.cast_pos.mpr hBase) (zero_lt_one.trans hNominal)
  have hRate : Tendsto (fun i ↦ rMax * (108 / rescaledKineticCoefficient * u i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hu.const_mul (108 / rescaledKineticCoefficient)).const_mul rMax
  filter_upwards [hFree, hDilute, hβ.eventually_gt_atTop (2 * rMax), hRate.eventually_lt_const zero_lt_one]
    with i hi hSmall hβi hRatei
  have hBoxSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_ge_atTop (20 * u i)
  have hBoxDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hi, hBoxSide, hBoxDensity, eventually_particles_pos (hρ i)] with box hSupport hSide hDensity hN
  intro v' b f' τ' K mesh m R r l hr n hn w width hWidthLo hWidthHi site cell
  have hN' : 0 < b.particles := hN
  have hRWidth : R ∈ Ico nominal RMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal RMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR₁ : 1 ≤ R := hNominal.le.trans hRWidth.1
  have hR : 0 ≤ R := zero_le_one.trans hR₁
  have hrBound : r ≤ rMax := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRWidth.2.le 2) ht.1.le
  have hl : 0 < l := by
    change 0 < (τ i).val⁻¹ / 2 - r
    linarith only [hβi, hrBound]
  let A := b.withParticles (b.particles - 1)
  have hNBound : (b.particles : ℝ) ≤ 2 * b.volume := (div_le_iff₀ b.volume_pos).1 hDensity.le
  have hBathBound : (A.particles : ℝ) ≤ 2 * A.volume :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hNBound
  have hZA := hardSpherePartitionFunction_pos_of_dilute_density A (a' i) (τ i) hSmall hSide hBathBound
  have hZB := hardSpherePartitionFunction_pos_of_dilute_density b (a' i) (τ i) hSmall hSide hNBound
  have hF := hSupport 1 hN'
  have hF' : canonicalFreeEnergy b (f i) (τ i) - canonicalFreeEnergy A (f i) (τ i) ≤
      108 / rescaledKineticCoefficient * u i := by
    simp only [Nat.cast_one, mul_one] at hF
    change canonicalFreeEnergy b (f i) (τ i) - 108 / rescaledKineticCoefficient * u i ≤
      canonicalFreeEnergy A (f i) (τ i) at hF
    linarith only [hF]
  have hSlope₀ : 0 ≤ 108 / rescaledKineticCoefficient * u i :=
    mul_nonneg (div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le) (a' i).property.le
  have hFin : r * (canonicalFreeEnergy b (f i) (τ i) - canonicalFreeEnergy A (f i) (τ i)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hF' hr.le).trans ((mul_le_mul_of_nonneg_right hrBound hSlope₀).trans hRatei.le)
  rw [hf] at hFin
  change canonicalSubperiodTerminalTrimmedDiameterCost b (f i) (τ i) l hr R w
    (torusTerminalCube b.side site w cell) ≤ ε
  rw [hf]
  exact hMesh t₀ ht b (a' i) (τ i) (mesh.siteCount_pos hBase) hn hN' hDensity.le hZA hZB hR₁ hl
    hFin hWidthLo hWidthHi site cell hr

end
end BoseEinstein
