import BoseEinstein.SparseProbeWarmInitialBinDrift

/-! Uniform Gaussian comparison in either reading direction under
an in-bin drift bound. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbe_anchorCell_meanError_sq from BoseEinstein.SparseProbeAnchorCellBridgeMajorant

noncomputable section

set_option maxHeartbeats 1200000 in
/-- The fixed anchor cell center can replace either of the pins that
varies with the old bath sample. The root-starting zero bin is included. -/
theorem exists_sparseProbePinnedBin_le_uniformReference_of_binDrift {W M buffer : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hBuffer : 0 < buffer) :
    ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ (L : SideLength) {τ : ℝ}, 1 / 2 ≤ τ →
    ∀ (u v center : Point) (s t : Time) (hst : s ≤ t) (readAnchor : Bool),
      (t : ℝ) ≤ 1 / 2 → 0 < (t : ℝ) - (s : ℝ) → (t : ℝ) - (s : ℝ) ≤ 1 / 8 →
      (readAnchor = true → buffer ≤ τ * (s : ℝ)) →
      (∀ j : Fin 3, ((t : ℝ) - (s : ℝ)) * (v j - u j) ^ 2 ≤ (2 * τ) * W) →
      (∀ j : Fin 3, |(if readAnchor then u j else v j) - center j| ≤ M) →
      let σ := Real.sqrt (2 * τ)
      let d := (t : ℝ) - (s : ℝ)
      let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
      let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
      let ref := if readAnchor then Bridge.mean center v s else Bridge.mean u center s
      Bridge.law.map (sparseProbePinnedBin L τ u v s t hst) ≤
        P • (sparseProbeReferenceBinRecord ref V D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord L) := by
  let PA := ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * (M ^ 2 / buffer) + 2 * W)) ^ 3)
  let PR := ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * (2 * M ^ 2) + 2 * W)) ^ 3)
  let P₀ := ENNReal.ofReal ((2 * Real.exp W) ^ 3)
  let P := PA + PR + P₀
  have hSum : P ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩
  have hPA : PA ≤ P := (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
  have hPR : PR ≤ P := (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  have hP₀ : P₀ ≤ P := le_add_of_nonneg_left bot_le
  refine ⟨P, hSum, ?_⟩
  intro L τ hτ u v center s t hst readAnchor ht hd hWidth hDelay hDrift hCell σ d V D ref
  have hτ₀ : 0 < τ := by linarith only [hτ]
  let ρ := (sparseProbeReferenceBinRecord ref V D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord L)
  have hScale {Q : ℝ≥0∞} (hQ : Q ≤ P) : Q • ρ ≤ P • ρ := by
    rw [Measure.le_iff]
    intro U _
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' hQ le_rfl
  change Bridge.law.map (sparseProbePinnedBin L τ u v s t hst) ≤ P • ρ
  cases readAnchor
  · by_cases hs : (0 : ℝ) < (s : ℝ)
    · have hMean (j : Fin 3) : ((1 - (s : ℝ)) * u j + (s : ℝ) * v j - Bridge.mean u center s j) ^ 2 ≤
          (2 * M ^ 2) * ((2 * τ) * (s : ℝ) / 2) := by
        change ((1 - (s : ℝ)) * u j + (s : ℝ) * v j -
          ((1 - (s : ℝ)) * u j + (s : ℝ) * center j)) ^ 2 ≤ _
        rw [show (1 - (s : ℝ)) * u j + (s : ℝ) * v j -
          ((1 - (s : ℝ)) * u j + (s : ℝ) * center j) = (s : ℝ) * (v j - center j) by ring]
        have h₁ : ((s : ℝ) * (v j - center j)) ^ 2 ≤ ((s : ℝ) * M) ^ 2 := by
          rw [← sq_abs, abs_mul, abs_of_nonneg hs.le]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hCell j) hs.le) _
        have h₂ : (s : ℝ) ^ 2 ≤ (s : ℝ) := by
          nlinarith only [mul_le_mul_of_nonneg_left s.property.2 hs.le]
        have h₃ : (s : ℝ) ≤ 2 * τ * (s : ℝ) := by
          have h := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * τ by linarith only [hτ]) hs.le
          simpa only [one_mul] using h
        exact h₁.trans (by
          rw [mul_pow]
          have hh := mul_le_mul_of_nonneg_right (h₂.trans h₃) (sq_nonneg M)
          nlinarith only [hh])
      exact (sparseProbePinnedBin_le_reference_of_binDrift L hτ₀ u v (Bridge.mean u center s)
        s t hst hs ht hd hWidth hW (by positivity) hDrift hMean).trans (hScale hPR)
    · have hs₀ : s = 0 := Subtype.ext (le_antisymm (not_lt.mp hs) s.property.1)
      subst s
      have ht₀ : (0 : ℝ) < (t : ℝ) := by
        change 0 < (t : ℝ) - 0 at hd
        simpa only [sub_zero] using hd
      have hDrift₀ (j : Fin 3) : (t : ℝ) * (v j - u j) ^ 2 ≤ (2 * τ) * W := by
        have h := hDrift j
        change ((t : ℝ) - 0) * (v j - u j) ^ 2 ≤ (2 * τ) * W at h
        simpa only [sub_zero] using h
      have hInit := sparseProbePhysicalDirectInitialBin_le_reference_of_binDrift L hτ₀ u v t hst ht₀ ht hW hDrift₀
      have href : ref = u := by
        unfold ref Bridge.mean
        ext j
        change (1 - 0) * u j + 0 * center j = u j
        ring
      have hV : V = 0 := by unfold V d; simp
      have hd₀ : d = (t : ℝ) := sub_zero _
      have hD : D = (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((t : ℝ) * (1 - (t : ℝ))) := by
        unfold D
        rw [hd₀]
      have hρ : ρ = (sparseProbeReferenceBinRecord u 0 D (σ * Real.sqrt (t : ℝ))).map
          (sparseProbeReadBinRecord L) := by unfold ρ; rw [href, hV, hd₀]
      refine (show Bridge.law.map (sparseProbePinnedBin L τ u v 0 t hst) ≤ P₀ • ρ from ?_).trans (hScale hP₀)
      rw [hρ, hD]
      exact hInit
  · have hDelayed := hDelay rfl
    have hs : (0 : ℝ) < (s : ℝ) := by
      by_contra! hNonpos
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hτ₀.le hNonpos)) (hBuffer.trans_le hDelayed)
    have hMean (j : Fin 3) : ((1 - (s : ℝ)) * u j + (s : ℝ) * v j - Bridge.mean center v s j) ^ 2 ≤
        (M ^ 2 / buffer) * ((2 * τ) * (s : ℝ) / 2) := by
      refine (sparseProbe_anchorCell_meanError_sq s u v center hM hCell j).trans ?_
      calc
        _ = M ^ 2 / buffer * buffer := by field_simp
        _ ≤ M ^ 2 / buffer * (τ * (s : ℝ)) := mul_le_mul_of_nonneg_left hDelayed (by positivity)
        _ = _ := by ring
    exact (sparseProbePinnedBin_le_reference_of_binDrift L hτ₀ u v (Bridge.mean center v s)
      s t hst hs ht hd hWidth hW (by positivity) hDrift hMean).trans (hScale hPA)

end
end BoseEinstein
