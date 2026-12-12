import BoseEinstein.WarmRoundedQuarterLongSupply
import BoseEinstein.CanonicalAnnularEnergyInputs

/-! Apply the checked warm hard-sphere replant quota in the native order
of the nominal-width, dilute and thermodynamic limits. -/

namespace BoseEinstein

open Filter Set GoodSiteRouting OAI.HardSphere
open scoped Topology

open private hardSphere_densityDilation_eq_radius from BoseEinstein.CanonicalAnnularEnergyInputs

noncomputable section

/-- Keep the relative old-root witness in the interaction-specific native
record used by the ordered rounded-witness filter. -/
def WarmRoundedHardSphereRetainedInput (W ζ gain arm δ A D clearance : ℝ) (M : ℕ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {n : ℕ} (S : Finset (Child n)) : Prop :=
  match v with
  | .hardSphere a => Nonempty (WarmRoundedHardSphereRetainedData W ζ gain arm δ A D clearance M b a T K μ S)
  | .bounded _ => False

/-- The physical relative retained mean and native weighted density cap
supply the original ordered warm long quota with a fixed positive gain. -/
theorem exists_eventually_warmRoundedHardSphereLongSupply_of_retainedData
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ δ A D clearance : ℝ}
    (hζ : ζ < 1) (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance) (M : ℕ)
    (hRetained : ∀ {gain arm : ℝ}, 0 < gain → gain ≤ 1 → 0 < arm → arm ≤ 2 → D ^ 2 * arm ≤ 64 * Real.pi →
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereRetainedInput (4 * (base : ℝ)) ζ gain arm δ A D clearance M)) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (fun b v τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b v τ μ S) := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := min 1 (β / 2)
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := lt_min zero_lt_one (half_pos hβ)
  have hβLess : β₀ < β := (min_le_right _ _).trans_lt (half_lt_self hβ)
  have hW : 0 < 4 * (base : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hBase)
  obtain ⟨gain, arm, quota, u₀, hGain, hGainHi, hArm, hArmHi, hRange, hQuota, hu₀, hLong⟩ :=
    exists_warmRoundedHardSphereLongSupply_of_retainedData hW hζ hδ hA hD hClearance (by norm_num : (0 : ℝ) ≤ 1)
      hβ₀ (min_le_left _ _) (by positivity : 0 < 2 * β) M
  refine ⟨gain, arm, quota, hGain, hGainHi, hArm, hArmHi, hQuota, ?_⟩
  have hRetained := hRetained hGain hGainHi hArm hArmHi hRange
  obtain ⟨hNative, _⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  let u (i : ℕ) := ρ i ^ (1 / 3 : ℝ) * a.val
  have hu (i : ℕ) : 0 < u i := mul_pos (Real.rpow_pos_of_pos (hρ i) _) a.property
  let r (i : ℕ) : SideLength := ⟨u i, hu i⟩
  have huLim : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Function.comp_apply, zero_mul] using h.mul_const a.val
  have hMuLim : Tendsto (fun i ↦ 108 / rescaledKineticCoefficient * u i) atTop (𝓝 0) := by
    simpa only [mul_zero] using huLim.const_mul (108 / rescaledKineticCoefficient)
  unfold EventuallyColdRoundedWitnesses at hRetained ⊢
  filter_upwards [hRetained] with nominal hNominal
  filter_upwards [hNominal, hNative.eventually_const_lt hβLess, hNative.eventually_lt_const (by linarith only [hβ] : β < 2 * β),
    huLim.eventually_lt_const hu₀, hMuLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with i hi hβi hβHi huSmall hμ
  have hv : (Interaction.hardSphere a).densityDilation (hρ i) = .hardSphere (r i) :=
    hardSphere_densityDilation_eq_radius a (hρ i) (hu i) rfl
  have hK : densityDilationHealingLength (.hardSphere a) (hρ i) = (Real.sqrt ((r i).val))⁻¹ := by
    unfold densityDilationHealingLength
    rw [hv]
    rfl
  have hμ' : 108 / rescaledKineticCoefficient * ((Interaction.hardSphere a).densityDilation (hρ i)).scatteringLength ≤ 1 := by
    rw [hv]
    exact hμ.le
  have hSide : Tendsto (fun box ↦ ((scaledBox (hρ i) box).side).val) (thermodynamic (ρ i)) atTop :=
    (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hFinite := hLong (r i) (densityDilationTemperature (hρ i) (T i)) huSmall.le hβi.le hβHi.le
    (fun box ↦ (scaledBox (hρ i) box).side) hSide
  filter_upwards [hi, hFinite] with box hBox hFinite
  intro b v T' K μ mesh m fineWidth n N V hV hValid
  let S := subperiodWitnessSites V hValid
  have hData := hBox mesh V hV hValid
  change WarmRoundedHardSphereRetainedInput _ _ _ _ _ _ _ _ _ b v T' K μ S at hData
  change WarmRoundedQuarterLongSupply gain arm quota b v T' μ S
  have hv' : v = .hardSphere (r i) := hv
  rw [hv']
  refine hFinite b rfl S hμ' ?_
  have hK' : K = (Real.sqrt ((r i).val))⁻¹ := hK
  simpa only [hv', hK', WarmRoundedHardSphereRetainedInput] using hData

end
end BoseEinstein
