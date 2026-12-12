import BoseEinstein.SparseProbeBridgeBinMajorantScales

/-! Uniform proposal majorants when one pin varies over an anchor cell. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped NNReal ENNReal

noncomputable section

private theorem sparseProbe_anchorCell_meanError_sq (s : Time) (u v c : Point) {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ j : Fin 3, |u j - c j| ≤ M) :
    ∀ j : Fin 3, ((1 - (s : ℝ)) * u j + (s : ℝ) * v j - Bridge.mean c v s j) ^ 2 ≤ M ^ 2 := by
  intro j
  change ((1 - (s : ℝ)) * u j + (s : ℝ) * v j -
    ((1 - (s : ℝ)) * c j + (s : ℝ) * v j)) ^ 2 ≤ _
  rw [show (1 - (s : ℝ)) * u j + (s : ℝ) * v j -
    ((1 - (s : ℝ)) * c j + (s : ℝ) * v j) = (1 - (s : ℝ)) * (u j - c j) by ring,
    ← sq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr s.property.2)]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr s.property.2) (abs_nonneg _))
    ((mul_le_mul_of_nonneg_left (hu j) (sub_nonneg.mpr s.property.2)).trans
      (mul_le_of_le_one_left hM (by linarith only [s.property.1]))) _

/-- After the buffer, all bridges starting in the same anchor cell
share a fixed independent reference law, at the same uniform constant. -/
theorem sparseProbePhysicalDirectBin_anchorCell_le_reference
    (L : SideLength) {τ : ℝ} (hτ : 0 < τ) (u v center : Point)
    (s t : Time) (hst : s ≤ t) (hs : (0 : ℝ) < (s : ℝ)) (ht : (t : ℝ) ≤ 1 / 2)
    (hd : 0 < (t : ℝ) - (s : ℝ)) (hd₁ : (t : ℝ) - (s : ℝ) ≤ 1 / 8)
    {H M δ₀ : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hδ₀ : 0 < δ₀) (hBuffer : δ₀ ≤ τ * (s : ℝ))
    (hPins : ∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * τ))
    (hCell : ∀ j : Fin 3, |u j - center j| ≤ M) :
    let σ := Real.sqrt (2 * τ)
    let d := (t : ℝ) - (s : ℝ)
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    Bridge.law.map (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime s t hst)) ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * (M ^ 2 / δ₀) + 2 * H ^ 2)) ^ 3) •
        (sparseProbeReferenceBinRecord (Bridge.mean center v s) V D (σ * Real.sqrt d)).map
          (sparseProbeReadBinRecord L) := by
  dsimp only
  apply sparseProbePhysicalDirectBin_le_reference_from_geometry L hτ u v (Bridge.mean center v s)
    s t hst hs ht hd hd₁ hH hPins
  intro j
  refine (sparseProbe_anchorCell_meanError_sq s u v center hM hCell j).trans ?_
  have hScale : M ^ 2 ≤ M ^ 2 / δ₀ * (τ * (s : ℝ)) := by
    calc
      _ = M ^ 2 / δ₀ * δ₀ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hBuffer (by positivity)
  convert hScale using 1
  ring

/-- Starting at the fixed root removes the buffer restriction on all
positive-start bins. The remote anchor center error is proportional to
the elapsed normalized time. -/
theorem sparseProbePhysicalDirectBin_rootCell_le_reference
    (L : SideLength) {τ : ℝ} (hτ : 1 / 2 ≤ τ) (u v center : Point)
    (s t : Time) (hst : s ≤ t) (hs : (0 : ℝ) < (s : ℝ)) (ht : (t : ℝ) ≤ 1 / 2)
    (hd : 0 < (t : ℝ) - (s : ℝ)) (hd₁ : (t : ℝ) - (s : ℝ) ≤ 1 / 8)
    {H M : ℝ} (_hH : 0 ≤ H) (_hM : 0 ≤ M)
    (hPins : ∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * τ))
    (hCell : ∀ j : Fin 3, |v j - center j| ≤ M) :
    let σ := Real.sqrt (2 * τ)
    let d := (t : ℝ) - (s : ℝ)
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    Bridge.law.map (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime s t hst)) ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * (2 * M ^ 2) + 2 * H ^ 2)) ^ 3) •
        (sparseProbeReferenceBinRecord (Bridge.mean u center s) V D (σ * Real.sqrt d)).map
          (sparseProbeReadBinRecord L) := by
  dsimp only
  apply sparseProbePhysicalDirectBin_le_reference_from_geometry L (by linarith only [hτ]) u v
    (Bridge.mean u center s) s t hst hs ht hd hd₁ _hH hPins
  intro j
  change ((1 - (s : ℝ)) * u j + (s : ℝ) * v j -
    ((1 - (s : ℝ)) * u j + (s : ℝ) * center j)) ^ 2 ≤ _
  rw [show (1 - (s : ℝ)) * u j + (s : ℝ) * v j -
    ((1 - (s : ℝ)) * u j + (s : ℝ) * center j) = (s : ℝ) * (v j - center j) by ring]
  have h₁ : ((s : ℝ) * (v j - center j)) ^ 2 ≤ ((s : ℝ) * M) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_nonneg s.property.1]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hCell j) s.property.1) _
  have h₂ : (s : ℝ) ^ 2 ≤ (s : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left s.property.2 s.property.1]
  have h₃ : (s : ℝ) ≤ 2 * τ * (s : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * τ by linarith only [hτ]) s.property.1
    simpa only [one_mul] using h
  exact h₁.trans (by
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right (h₂.trans h₃) (sq_nonneg M)
    nlinarith only [hh])

end
end BoseEinstein
