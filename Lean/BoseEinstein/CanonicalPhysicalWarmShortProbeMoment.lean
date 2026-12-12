import BoseEinstein.CanonicalWarmShortProbeMoment
import BoseEinstein.CanonicalPhysicalRemovalSupportingLine
import BoseEinstein.CanonicalDensityDilationGeneral
import BoseEinstein.BelowCriticalEndpoint

/-! The warm sparse short-cycle estimate for the actual bounded and hard-sphere laws. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
open private scaledInverseTemperature_densityDilationTemperature from
  BoseEinstein.CanonicalPhysicalRemovalSupportingLine

noncomputable section

private theorem warm_thermalDensity_eq {θ : ℝ} (hθ : 0 < θ) :
    zetaThreeHalves * ((4 * Real.pi) / (idealTemperature 1 * θ)) ^ (-(3 / 2 : ℝ)) =
      θ ^ (3 / 2 : ℝ) := by
  let T : Temperature := ⟨idealTemperature 1 * θ, mul_pos (idealTemperature_pos one_pos) hθ⟩
  have h := scaledIdealDensity_eq one_pos T
  rw [scaledInverseTemperature_eq_reducedTemperature one_pos] at h
  change zetaThreeHalves * ((4 * Real.pi) /
    (idealTemperature 1 * (idealTemperature 1 * θ / idealTemperature 1))) ^ (-(3 / 2 : ℝ)) =
      (idealTemperature 1 * θ / idealTemperature 1) ^ (3 / 2 : ℝ) at h
  rwa [mul_div_cancel_left₀ _ (idealTemperature_pos one_pos).ne'] at h

private theorem eventually_warmShortProbe_partition_pos
    {ι : Type*} {f : Filter ι} (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ f (𝓝 0)) :
    ∀ᶠ i in f, ∀ᶠ b in thermodynamic (ρ i), 0 < interactionPartitionFunction b v (T i) :=
  ((tendsto_nhdsWithin_iff.2 ⟨hρ₀, Eventually.of_forall hρ⟩).eventually
    (eventually_canonical_partition_pos v)).mono fun i hi ↦ hi.mono fun _ hb ↦ hb (T i)

/-- In physical coordinates the normalized short-cycle occupation has
upper Laplace density `θ^(3/2) + ε` per unit of `ρ * |D|`. The bound
holds at once for all sparse probe lists and all admissible cutoffs. -/
theorem exists_eventually_physicalWarmShortProbeMoment
    {ι : Type*} {f : Filter ι} (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ f (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) f (𝓝 θ))
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) (κ : ℝ)
    {clockCap ε : ℝ} (hClockCap : 0 ≤ clockCap) (hε : 0 < ε) :
    ∃ fieldCap > 0, ∀ᶠ i in f, ∀ᶠ b in thermodynamic (ρ i),
      CanonicalWarmShortProbeMomentBound b v (T i) C ν κ (ρ i)
        (canonicalRemovalSlope v (ρ i) (T i)) clockCap fieldCap (θ ^ (3 / 2 : ℝ) + ε) := by
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  let μ (i : ι) := canonicalRemovalSlope v (ρ i) (T i)
  have hμ (i : ι) : 0 < μ i := by
    dsimp only [μ, canonicalRemovalSlope]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (scaledInverseTemperature_pos (hρ i) (T i)))
      (T i).property) (mul_pos (Real.rpow_pos_of_pos (hρ i) _) v.scatteringLength_pos)
  have hSide (i : ι) : Tendsto (fun b : Box ↦ b.side.val ^ 2 * (T i).val)
      (thermodynamic (ρ i)) atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_side_thermodynamic (ρ i))).atTop_mul_const (T i).property
  have h := exists_eventually_canonicalWarmShortProbeMoment_of_support
    (fun i ↦ thermodynamic (ρ i)) (fun _ b ↦ b) (fun _ ↦ v) T ρ μ hρ hμ
    hC hν κ hClockCap hβ₀ hε (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
    (tendsto_inv_temperature_mul_canonicalRemovalSlope v ρ T hρ hρ₀ hθ hWarm) hSide
    (eventually_warmShortProbe_partition_pos v ρ T hρ hρ₀)
    (eventually_canonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm)
  simpa only [μ, β₀, warm_thermalDensity_eq hθ] using h

private theorem native_removalRate_eq {ρ : ℝ} (hρ : 0 < ρ) (v : Interaction) (T : Temperature) :
    (densityDilationTemperature hρ T).val⁻¹ *
      (108 / rescaledKineticCoefficient * (v.densityDilation hρ).scatteringLength) =
      T.val⁻¹ * canonicalRemovalSlope v ρ T := by
  change ((scaledInverseTemperature ρ T * rescaledKineticCoefficient)⁻¹)⁻¹ * _ = _
  rw [inv_inv, v.scatteringLength_densityDilation hρ, canonicalRemovalSlope]
  field_simp [rescaledKineticCoefficient_pos.ne', T.property.ne']

/-- In density-one coordinates the same estimate has upper Laplace
density `θ^(3/2) + ε` per unit of the actual probe union volume. The
clock condition is uniform up to a fixed multiple of the healing scale. -/
theorem exists_eventually_scaledWarmShortProbeMoment
    {ι : Type*} {f : Filter ι} (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ f (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) f (𝓝 θ))
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) (κ : ℝ)
    {clockCap ε : ℝ} (hClockCap : 0 ≤ clockCap) (hε : 0 < ε) :
    ∃ fieldCap > 0, ∀ᶠ i in f, ∀ᶠ b in thermodynamic (ρ i),
      CanonicalWarmShortProbeMomentBound (scaledBox (hρ i) b) (v.densityDilation (hρ i))
        (densityDilationTemperature (hρ i) (T i)) C ν κ 1
        (108 / rescaledKineticCoefficient * (v.densityDilation (hρ i)).scatteringLength)
        clockCap fieldCap (θ ^ (3 / 2 : ℝ) + ε) := by
  let B (i : ι) (b : Box) := scaledBox (hρ i) b
  let w (i : ι) := v.densityDilation (hρ i)
  let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
  let μ (i : ι) := 108 / rescaledKineticCoefficient * (w i).scatteringLength
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hμ (i : ι) : 0 < μ i := by
    dsimp only [μ]
    positivity [rescaledKineticCoefficient_pos, (w i).scatteringLength_pos]
  have hβ : Tendsto (fun i ↦ scaledInverseTemperature 1 (τ i)) f (𝓝 β₀) := by
    simpa only [τ, scaledInverseTemperature_densityDilationTemperature] using
      (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hRate : Tendsto (fun i ↦ (τ i).val⁻¹ * μ i) f (𝓝 0) := by
    simpa only [τ, μ, w, native_removalRate_eq] using
      tendsto_inv_temperature_mul_canonicalRemovalSlope v ρ T hρ hρ₀ hθ hWarm
  have hSide (i : ι) : Tendsto (fun b ↦ (B i b).side.val ^ 2 * (τ i).val)
      (thermodynamic (ρ i)) atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i)))).atTop_mul_const (τ i).property
  have hZ : ∀ᶠ i in f, ∀ᶠ b in thermodynamic (ρ i), 0 < interactionPartitionFunction (B i b) (w i) (τ i) := by
    simpa only [B, w, τ, interactionPartitionFunction_densityDilation] using
      eventually_warmShortProbe_partition_pos v ρ T hρ hρ₀
  have h := exists_eventually_canonicalWarmShortProbeMoment_of_support
    (fun i ↦ thermodynamic (ρ i)) B w τ (fun _ ↦ 1) μ (fun _ ↦ one_pos) hμ
    hC hν κ hClockCap hβ₀ hε hβ hRate hSide hZ
    (eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm)
  simpa only [B, w, τ, μ, β₀, warm_thermalDensity_eq hθ] using h

end
end BoseEinstein
