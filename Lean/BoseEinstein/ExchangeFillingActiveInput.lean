import BoseEinstein.ExchangeFillingActivePhysicalLimit

/-! The actual attractive spectral input and its negligible surface cost. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology

noncomputable section

set_option maxHeartbeats 1400000 in
/-- For the active weakly attractive sparse field, select the true Gibbs
input with exact terminal means. Its untilted free-energy excess in the
physical units of the joint exchange is negligible at the surface scale. -/
theorem exists_exchangeFilling_activeAttractivePhysicalInput
    {ι : Type*} (l : Filter ι) (b : ι → Box) (a : ι → SideLength) (T : ι → Temperature)
    (β K h r probes μ : ι → ℝ) (j : ∀ i, Fin ((b i).particles + 1))
    (f : ∀ i, Torus (b i).side → ℝ) (fieldCap : ι → ℝ) {C G ν : ℝ}
    (hC : 0 ≤ C) (hν : ν < 1) (hScale : Tendsto (fun i ↦ r i / K i) l (𝓝 0))
    (hFields : ∀ᶠ i in l, 0 < β i ∧ (T i).val = (β i * rescaledKineticCoefficient)⁻¹ ∧
      0 < h i ∧ 0 < r i ∧ 0 < K i ∧ probes i ≤ h i * G * (K i / r i) ^ ν ∧
      Measurable (f i) ∧ (∀ᵐ x ∂volume, ContinuousAt (f i) x) ∧
      (∀ x, 0 ≤ f i x) ∧ (∀ x, f i x ≤ fieldCap i) ∧
      0 < interactionPartitionFunction (b i) (.hardSphere (a i)) (T i) ∧
      staticFieldMaxSectorRatio (b i) (.hardSphere (a i)) (T i) (f i) 1 (μ i) =
        staticFieldSectorRatio (b i) (.hardSphere (a i)) (T i) (f i) 1 (μ i) (j i) ∧
      canonicalFreeEnergy (b i) (.hardSphere (a i)) (T i) -
        μ i * (((b i).particles : ℝ) - (j i).val) ≤
        canonicalFreeEnergy ((b i).withParticles (j i)) (.hardSphere (a i)) (T i) ∧
      (T i).val * Real.log (staticFieldMaxSectorRatio (b i) (.hardSphere (a i)) (T i) (fun x ↦ 2 * f i x) 1 (μ i)) ≤
        C * probes i * r i) :
    let v (i : ι) := Interaction.hardSphere (a i)
    let B (i : ι) := (b i).withParticles (j i)
    ∃ S : Set ι, S ∈ l ∧
      ∃ U : ∀ i : S, SectorSpectralTrial (B i.val) (v i.val),
      let excess (i : S) :=
        rescaledKineticCoefficient * (U i).energy - (U i).entropy / β i.val -
          rescaledKineticCoefficient * canonicalFreeEnergy (b i.val) (v i.val) (T i.val) +
          (rescaledKineticCoefficient * μ i.val) * (((b i.val).particles : ℝ) - (j i.val).val)
      Tendsto (fun i : S ↦ excess i / (h i.val * K i.val))
        (comap (Subtype.val : S → ι) l) (𝓝 0) ∧
      ∀ i : S, 0 ≤ excess i ∧
        ∀ {Q : Set (Torus (b i.val).side)}, MeasurableSet Q →
          (∫ X, (localNumber Q X : ℝ) ∂(U i).exchangePositionMeasure) =
            ∫ p, canonicalTerminalCount (B i.val) Q (fun _ ↦ univ) p
              ∂canonicalStaticFieldTiltedLaw (B i.val) (v i.val) (T i.val) (f i.val) 1 := by
  intro v B
  let S : Set ι := {i | 0 < β i ∧ (T i).val = (β i * rescaledKineticCoefficient)⁻¹ ∧
      0 < h i ∧ 0 < r i ∧ 0 < K i ∧ probes i ≤ h i * G * (K i / r i) ^ ν ∧
      Measurable (f i) ∧ (∀ᵐ x ∂volume, ContinuousAt (f i) x) ∧
      (∀ x, 0 ≤ f i x) ∧ (∀ x, f i x ≤ fieldCap i) ∧
      0 < interactionPartitionFunction (b i) (v i) (T i) ∧
      staticFieldMaxSectorRatio (b i) (v i) (T i) (f i) 1 (μ i) =
        staticFieldSectorRatio (b i) (v i) (T i) (f i) 1 (μ i) (j i) ∧
      canonicalFreeEnergy (b i) (v i) (T i) - μ i * (((b i).particles : ℝ) - (j i).val) ≤
        canonicalFreeEnergy (B i) (v i) (T i) ∧
      (T i).val * Real.log (staticFieldMaxSectorRatio (b i) (v i) (T i) (fun x ↦ 2 * f i x) 1 (μ i)) ≤
        C * probes i * r i}
  have hS : S ∈ l := hFields
  have hChoose (i : S) : ∃ U : SectorSpectralTrial (B i.val) (v i.val),
      U.energy - (T i.val).val * U.entropy - canonicalFreeEnergy (b i.val) (v i.val) (T i.val) +
        μ i.val * (((b i.val).particles : ℝ) - (j i.val).val) ∈ Icc 0 (C * probes i.val * r i.val) ∧
      ∀ {Q : Set (Torus (b i.val).side)}, MeasurableSet Q →
        (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) =
          ∫ p, canonicalTerminalCount (B i.val) Q (fun _ ↦ univ) p
            ∂canonicalStaticFieldTiltedLaw (B i.val) (v i.val) (T i.val) (f i.val) 1 := by
    obtain ⟨_, _, _, _, _, _, hf, hfc, hf₀, hfC, hZ, hActive, hSupport, hPressure⟩ := i.property
    obtain ⟨U, hE, hCount⟩ := exists_activeAttractiveFieldExchangeTerminalCountLaw (b i) (a i) (T i)
      hf hfc hf₀ hfC (μ i) (j i) hZ hActive hSupport
    exact ⟨U, ⟨hE.1, hE.2.trans hPressure⟩, hCount⟩
  choose U hU hCount using hChoose
  let c := rescaledKineticCoefficient
  have hc := rescaledKineticCoefficient_pos
  let E (i : S) := c * ((U i).energy - (T i.val).val * (U i).entropy - canonicalFreeEnergy (b i.val) (v i.val) (T i.val) +
    μ i.val * (((b i.val).particles : ℝ) - (j i.val).val))
  have hExact (i : S) : E i =
      rescaledKineticCoefficient * (U i).energy - (U i).entropy / β i.val -
        rescaledKineticCoefficient * canonicalFreeEnergy (b i.val) (v i.val) (T i.val) +
        (rescaledKineticCoefficient * μ i.val) * (((b i.val).particles : ℝ) - (j i.val).val) := by
    obtain ⟨hβ, hT, _⟩ := i.property
    dsimp only [E, c]
    rw [hT]
    field_simp [hβ.ne', hc.ne']
  refine ⟨S, hS, U, ?_, ?_⟩
  · change Tendsto (fun i : S ↦ _ / _) _ _
    simp_rw [← hExact]
    apply tendsto_exchangeFillingActiveExcess_div_surfaceEnergy (C := c * C)
      (G := G) (ν := ν) (mul_nonneg hc.le hC) hν (hScale.comp tendsto_comap)
    refine Eventually.of_forall fun i ↦ ?_
    obtain ⟨_, _, hh, hr, hk, hGeom, _⟩ := i.property
    have hUpper := mul_le_mul_of_nonneg_left (hU i).2 hc.le
    exact ⟨hh, hr, hk, mul_nonneg hc.le (hU i).1, hUpper.trans_eq (by ring), hGeom⟩
  · intro i
    refine ⟨?_, hCount i⟩
    dsimp only
    rw [← hExact i]
    exact mul_nonneg hc.le (hU i).1

end
end BoseEinstein
