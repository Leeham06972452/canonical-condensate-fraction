import BoseEinstein.TrialUpperCanonical
import BoseEinstein.LocalEquilibriumCriticalFreeEnergy

/-! The leading canonical free energy at the critical density. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem trialUpper_canonicalIdealPressure_eq {β : ℝ} (hβ : 0 < β) :
    let c := rescaledKineticCoefficient
    let T : Temperature := ⟨(β * c)⁻¹, inv_pos.2 (mul_pos hβ rescaledKineticCoefficient_pos)⟩
    canonicalIdealPressure T = (idealContinuumLogPressure β / β) / c := by
  intro c T
  have hβ' : scaledInverseTemperature 1 T = β := by
    unfold scaledInverseTemperature densityLength T
    simp only [Real.one_rpow, one_pow, one_mul, div_inv_eq_mul]
    unfold c rescaledKineticCoefficient
    field_simp [Real.pi_ne_zero]
  rw [canonicalIdealPressure, hβ']
  change (β * c)⁻¹ * idealContinuumLogPressure β = _
  ring

set_option maxHeartbeats 1200000 in
/-- Physical Fock trials at fixed densities above one and interpolation
with the vacuum prove the leading critical free energy, both in the bulk
and in the subsequent canonical thermodynamic limit. -/
theorem trialUpper_canonicalFreeEnergy_at_critical {ι : Type*} {l : Filter ι}
    (v : ι → Interaction) (β d : ι → ℝ) (hβPos : ∀ i, 0 < β i)
    {β₀ Rmax : ℝ} (hβ₀ : 0 < β₀) (hβ : ∀ᶠ i in l, β₀ ≤ β i)
    (hu : Tendsto (fun i ↦ (v i).scatteringLength) l (𝓝 0))
    (huPos : ∀ᶠ i in l, 0 < (v i).scatteringLength)
    (hRange : ∀ᶠ i in l, confinementRange (v i) ≤ Rmax * (v i).scatteringLength)
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) l (𝓝 1))
    (hd : Tendsto d l (𝓝 1)) :
    let c := rescaledKineticCoefficient
    let T (i : ι) : Temperature := ⟨(β i * c)⁻¹, inv_pos.2 (mul_pos (hβPos i) rescaledKineticCoefficient_pos)⟩
    let P (i : ι) := idealContinuumLogPressure (β i) / β i
    Tendsto (fun i ↦ c * canonicalBulkFreeEnergy (v i) (T i) (d i) + P i) l (𝓝 0) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ B in thermodynamic (d i),
        |c * canonicalSpecificFreeEnergy B (v i) (T i) + P i| < ε := by
  intro c T P
  let u (i : ι) := (v i).scatteringLength / c
  let b (i : ι) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hPack := eventually_canonicalPacking_of_scatteringRange v (D := 2) hu hRange
  have hPressure (i : ι) : canonicalIdealPressure (T i) = P i / c := trialUpper_canonicalIdealPressure_eq (hβPos i)
  have hζ : 0 ≤ zetaFiveHalves := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hPr : ∀ᶠ i in l, canonicalIdealPressure (T i) ≤ (idealContinuumLogPressure β₀ / β₀) / c := by
    filter_upwards [hβ] with i hi
    have hL : idealContinuumLogPressure (β i) ≤ idealContinuumLogPressure β₀ := by
      unfold idealContinuumLogPressure
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hβ₀ hi (by norm_num)) hζ
    have hL₀ : 0 ≤ idealContinuumLogPressure β₀ := by
      unfold idealContinuumLogPressure
      exact mul_nonneg (Real.rpow_nonneg hβ₀.le _) hζ
    rw [hPressure]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hL (hβPos i).le).trans (div_le_div_of_nonneg_left hL₀ hβ₀ hi)) hc.le
  have hTarget : ∀ y ∈ Ioo (1 : ℝ) 2, ∃ η > (0 : ℝ), HasLocalFockDensityUpperBounds l v T u b
      (fun i ↦ canonicalIdealPressure (T i)) (fun _ ↦ y) η := by
    intro y hy
    let η := (y - 1) / 2
    have hη : 0 < η := half_pos (sub_pos.2 hy.1)
    have hWindow : η ≤ y - 1 := (half_lt_self (sub_pos.2 hy.1)).le
    refine ⟨η, hη, ?_⟩
    have h := hasLocalFockDensityUpperBounds_physical v β (fun _ ↦ y) hβPos hβ₀ hβ hu huPos hRange
      hb tendsto_const_nhds hWindow
    simp_rw [hPressure]
    exact h
  have hNative := tendsto_canonicalBulkFreeEnergy_add_idealPressure_at_critical_of_fockDensityUpperBounds
    one_lt_two hd (huPos.mono (fun _ hi ↦ div_pos hi hc)) (by simpa only [zero_div] using hu.div_const c)
    hb hPack hPr hTarget
  have hConvert (i : ι) (F : ℝ) : c * (F + canonicalIdealPressure (T i)) = c * F + P i := by
    rw [hPressure i]
    field_simp [hc.ne']
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero, hConvert] using hNative.const_mul c
  · intro ε hε
    have hTol := eventually_canonicalSpecificFreeEnergy_add_pressure_at_critical one_lt_two hd hPack hNative
      (ε / c) (div_pos hε hc)
    filter_upwards [hTol] with i hi
    filter_upwards [hi] with B hB
    rw [← hConvert, abs_mul, abs_of_pos hc]
    exact (lt_div_iff₀ hc).1 hB |>.trans_eq' (mul_comm _ _)

end
end BoseEinstein
