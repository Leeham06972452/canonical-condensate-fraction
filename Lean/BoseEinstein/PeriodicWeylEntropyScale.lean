import BoseEinstein.FockHusimiWeylReplacement

/-!
# Selecting an infrared scale from the canonical entropy density defect
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- The normalized canonical entropy defect is sufficient for the
physical Weyl replacement cost, with a cutoff independent of the probe. -/
theorem tendsto_physicalWeylReplacementCost_of_normalizedDefect
    {ι : Type*} {l : Filter ι} {L : ι → SideLength} {r defect : ι → ℝ} {β₀ : ℝ}
    (h₀ : 0 < β₀) (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hd : ∀ i, 0 ≤ defect i)
    (hD : Tendsto (fun i ↦ defect i / ((L i).val ^ 3 * r i ^ 2)) l (𝓝 0))
    (f : Position → ℂ) :
    Tendsto (fun i ↦ physicalWeylReplacementCoefficient (L i) β₀ (r i) f * defect i) l (𝓝 0) := by
  let C := Real.pi ^ 2 * (1 + ∫ x, ‖f x‖) ^ 2 * (1 + (β₀ * rescaledKineticCoefficient)⁻¹) / 4
  have hTop : Tendsto (fun i ↦ C * (defect i / ((L i).val ^ 3 * r i ^ 2))) l (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
    (Eventually.of_forall (fun i ↦ mul_nonneg (physicalWeylReplacementCoefficient_nonneg _ _ _ _) (hd i)))
  filter_upwards [(tendsto_order.mp hr₀).2 1 zero_lt_one] with i hi
  have h := mul_le_mul_of_nonneg_right (physicalWeylReplacementCoefficient_le (L i) h₀ (hr i) hi.le f) (hd i)
  exact h.trans_eq (by change C / ((L i).val ^ 3 * r i ^ 2) * defect i = _; ring)

/-- A vanishing entropy density permits a positive momentum threshold
decreasing slowly enough that the defect divided by its square also vanishes. -/
theorem exists_weylLowCutoff_of_entropyDensity
    {ι : Type*} {l : Filter ι} {L : ι → SideLength} {δ : ι → ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ l (𝓝 0)) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ Tendsto r l (𝓝 0) ∧
      Tendsto (fun i ↦ δ i / r i ^ 2) l (𝓝 0) := by
  let r (i : ι) := max (Real.sqrt (Real.sqrt (δ i))) (Real.sqrt ((L i).val⁻¹))
  have hr (i : ι) : 0 < r i :=
    (Real.sqrt_pos.mpr (inv_pos.mpr (L i).property)).trans_le (le_max_right _ _)
  have hInv : Tendsto (fun i ↦ (L i).val⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hr₀ : Tendsto r l (𝓝 0) := by
    simpa only [r, Real.sqrt_zero, max_self] using hδ₀.sqrt.sqrt.max hInv.sqrt
  refine ⟨r, hr, hr₀, ?_⟩
  have hTop : Tendsto (fun i ↦ Real.sqrt (δ i)) l (𝓝 0) := by simpa only [Real.sqrt_zero] using hδ₀.sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
    (fun i ↦ div_nonneg (hδ i) (sq_nonneg _))
  intro i
  have hSquare : Real.sqrt (δ i) ≤ r i ^ 2 := by
    rw [← Real.sq_sqrt (Real.sqrt_nonneg (δ i))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  apply (div_le_iff₀ (sq_pos_of_pos (hr i))).mpr
  calc
    δ i = Real.sqrt (δ i) * Real.sqrt (δ i) := (Real.mul_self_sqrt (hδ i)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hSquare (Real.sqrt_nonneg _)

/-- A single infrared cutoff works for every local Weyl probe as soon as
the positive part of the actual canonical entropy defect per volume vanishes. -/
theorem exists_weylLowCutoff_of_canonicalEntropyDensity
    {ι : Type*} {l : Filter ι} {b : ι → Box} {v : ι → Interaction}
    (s : ∀ i, SectorSpectralTrial (b i) (v i)) {β m : ι → ℝ}
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hD : Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / (b i).side.val ^ 3) l (𝓝 0)) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ Tendsto r l (𝓝 0) ∧
      ∀ β₀ : ℝ, 0 < β₀ → ∀ f : Position → ℂ,
        Tendsto (fun i ↦ physicalWeylReplacementCoefficient (b i).side β₀ (r i) f *
          (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
            (idealModeGap (b i).side (β i) (m i)))).toReal) l (𝓝 0) := by
  let D (i : ι) := (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
    (idealModeGap (b i).side (β i) (m i)))).toReal
  have hPos (i : ι) : 0 ≤ D i := ENNReal.toReal_nonneg
  obtain ⟨r, hr, hr₀, hR⟩ := exists_weylLowCutoff_of_entropyDensity hL
    (fun i ↦ div_nonneg (hPos i) (pow_nonneg (b i).side.property.le _)) hD
  refine ⟨r, hr, hr₀, fun β₀ hβ₀ f ↦ ?_⟩
  apply tendsto_physicalWeylReplacementCost_of_normalizedDefect hβ₀ hr hr₀ hPos _ f
  simpa only [div_div] using hR

end
end BoseEinstein

