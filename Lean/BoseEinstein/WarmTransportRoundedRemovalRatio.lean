import BoseEinstein.CanonicalRemovedSectorPartition
import BoseEinstein.OpenArmWholePeriodCanonicalRoundedWarmMean

/-! A uniform warm partition ratio for the actual rounded removal window. -/

namespace BoseEinstein

open Filter Set MarkedSegment
open scoped Topology

noncomputable section

/-- Removal of the actual odd window in a rounded warm site has the stated
partition-ratio bound whenever the removed sector exists. -/
def RoundedWarmRemovalRatioAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ budget : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let P := halfPieces ⌊t₀ * r ^ 2 / β⌋₊
    P ≤ b.particles →
    let a := b.withParticles (b.particles - P)
    0 < interactionPartitionFunction a v τ ∧ 0 < interactionPartitionFunction b v τ ∧
      interactionPartitionFunction a v τ / interactionPartitionFunction b v τ ≤ 1 + budget

set_option maxHeartbeats 1700000 in
/-- For warm temperature and each fixed nominal scale, the physical
one-window removal ratio has arbitrarily small excess above one. -/
theorem eventually_roundedWarmRemovalRatio
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {t₀ nominal ε : ℝ} (ht₀ : 0 < t₀)
    (hNominal : 0 < nominal) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      RoundedWarmRemovalRatioAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
        (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
        base nominal t₀ ε := by
  let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let W (i : ℕ) := v.densityDilation (hρ i)
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let βMin := β₀ / 2
  let RMax := (base : ℝ) * nominal
  let K := halfPieces ⌊t₀ * RMax ^ 2 / βMin⌋₊
  let slope (i : ℕ) := 108 / rescaledKineticCoefficient * (W i).scatteringLength
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := by dsimp only [βMin]; positivity
  have hβSmall : βMin < β₀ := by dsimp only [βMin]; linarith only [hβ₀]
  have hLimit : Tendsto β atTop (𝓝 β₀) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hTemp := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hRatio := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hSlope₀ : Tendsto slope atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [slope, W, Interaction.scatteringLength_densityDilation, zero_mul, mul_zero, Function.comp_apply]
      using (h.mul_const v.scatteringLength).const_mul (108 / rescaledKineticCoefficient)
  have hExp : Tendsto (fun i ↦ Real.exp ((τ i).val⁻¹ * (slope i * (K : ℝ)))) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hTemp.mul (hSlope₀.mul_const (K : ℝ)))
    simpa only [τ, zero_mul, mul_zero, Real.exp_zero, Function.comp_def] using h
  have hBase : 0 < base := zero_lt_one.trans hbase
  filter_upwards [hRatio, hLimit.eventually_const_lt hβSmall,
    hExp.eventually_lt_const (by linarith : (1 : ℝ) < 1 + ε)] with i hR hβ hSmall
  filter_upwards [hR] with box hR
  let b := scaledBox (hρ i) box
  intro L mesh r P hP a
  have hr : r ∈ Ico nominal RMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal RMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr₀ := hNominal.trans_le hr.1
  have hK : P ≤ K := by
    have hT : ⌊t₀ * r ^ 2 / β i⌋₊ ≤ ⌊t₀ * RMax ^ 2 / βMin⌋₊ := by
      apply Nat.floor_mono
      exact (div_le_div_of_nonneg_left (mul_nonneg ht₀.le (sq_nonneg r)) hβMin hβ.le).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr₀.le hr.2.le 2) ht₀.le) hβMin.le)
    change halfPieces ⌊t₀ * r ^ 2 / β i⌋₊ ≤ halfPieces ⌊t₀ * RMax ^ 2 / βMin⌋₊
    unfold halfPieces
    omega
  obtain ⟨hRemoved, hFull, hCompare⟩ := hR P hP
  refine ⟨hRemoved, hFull, ?_⟩
  have hNative : 0 < (τ i).val⁻¹ := inv_pos.mpr (τ i).property
  have hRaw := hCompare (τ i).val⁻¹ hNative.le
  rw [div_self hNative.ne', Real.rpow_one] at hRaw
  have hSlope : 0 ≤ slope i := by
    dsimp only [slope]
    exact mul_nonneg (div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)
      (Interaction.scatteringLength_pos _).le
  have hExponent : (τ i).val⁻¹ * (slope i * (P : ℝ)) ≤ (τ i).val⁻¹ * (slope i * (K : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) hSlope) hNative.le
  exact (hRaw.trans (Real.exp_le_exp.mpr hExponent)).trans hSmall.le

end
end BoseEinstein
