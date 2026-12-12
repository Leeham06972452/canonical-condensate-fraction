import BoseEinstein.WarmQuarterOccupancyFromNativeAuxiliary

/-! Direct ordered pressure on the actual closed warm quarter probes. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Topology

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The rounded witness geometry supplies the separated reference layout
and weighted field budget from the ordered physical coarse occupancy. -/
theorem exists_eventually_roundedWarmQuarterCoarseBathInputs_of_occupancy
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain mass : ℝ} (hζ : ζ ≤ 1) (hGain : 0 ≤ gain)
    (hOccupancy : EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass)) :
    ∃ energy : ℝ, 0 ≤ energy ∧ EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (WarmRoundedQuarterCoarseBathInputs gain mass energy (4 * (base : ℝ) + 1)) := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := half_pos hβ
  let energy := gain * 2 * ((base : ℝ) ^ 3 * 216) / 64 + β₀⁻¹
  have hEnergy : 0 ≤ energy := by dsimp only [energy]; positivity
  refine ⟨energy, hEnergy, ?_⟩
  obtain ⟨hNative, _⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  unfold EventuallyColdRoundedWitnesses at hOccupancy ⊢
  filter_upwards [hOccupancy] with nominal hNominal
  filter_upwards [hNominal, hNative.eventually_const_lt (half_lt_self hβ),
    hHealing.eventually_ge_atTop (1 : ℝ), hHealing.eventually_ge_atTop ((base : ℝ) * nominal)]
    with i hiOccupancy hiβ hiHealing hiScale
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hiOccupancy, hDensity] with box hbOccupancy hbDensity
  intro b w τ K μ mesh m r n N V hV hValid
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hH : torusMeshWidth b.side n = mesh.coarseSide := by
    change b.side.val / ((base ^ mesh.coarseLevel : ℕ) : ℝ) = mesh.coarseSide
    apply (div_eq_iff (by exact_mod_cast (pow_pos hBase mesh.coarseLevel).ne')).mpr
    rw [mul_comm, Nat.cast_pow]
    exact mesh.coarse_tiling
  have hFine : torusMeshWidth b.side m ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  exact warmQuarterCoarseBathInputs_of_balanced b w τ hMesh (pow_pos hBase _) (pow_pos hBase _) hBase
    hiHealing hGain hβ₀ hiβ.le hζ (show b.density ≤ 2 from hbDensity.le)
    (hH.symm ▸ mesh.coarseSide_mem.1) (hH.symm ▸ mesh.coarseSide_mem.2.le) hFine
    V hV hValid (hbOccupancy mesh V hV hValid)

/-- The active long quota and native repulsive auxiliary bounds imply
the pressure deficit on the same closed quarter probes for both interactions. -/
theorem exists_eventually_roundedWarmQuarterNegativePressure_of_nativeAuxiliaryAndRetained
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D gain arm quota : ℝ} (hζ : ζ ≤ 1)
    (hD : 0 ≤ D) (hGain : 0 < gain) (hArm : 0 < arm) (hQuota : 0 < quota) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary D l₀ gain) →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S) →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ _ _ _ S ↦ WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S)) := by
  obtain ⟨l₀, mass, hl₀, hl₁, hMass, hOccupancy⟩ :=
    exists_eventually_roundedWarmQuarterCoarseOccupancy_of_nativeAuxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm
      base ζ hD hGain.le
  refine ⟨l₀, hl₀, hl₁, fun hAux hRetained ↦ ?_⟩
  obtain ⟨energy, hEnergy, hCoarse⟩ :=
    exists_eventually_roundedWarmQuarterCoarseBathInputs_of_occupancy v ρ T hρ hρ₀ hθ hWarm
      hBase hζ hGain.le (hOccupancy hAux)
  refine eventually_roundedWarmQuarterNegativePressure_of_retainedAndThermalBath
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ hGain hArm hQuota hRetained (fun P tolerance hTolerance ↦ ?_)
  obtain ⟨C, _, hLinear⟩ := exists_eventually_roundedWarmQuarterLinearBath_of_coarse v ρ T hρ hρ₀
    hθ hθ₁ hWarm hBase ζ hGain.le hMass hEnergy hCoarse P
  exact eventually_roundedWarmQuarterWeightedBathBudget_of_linear v ρ T hρ hρ₀ base ζ gain P hTolerance
    (C := C) hLinear

end
end BoseEinstein

