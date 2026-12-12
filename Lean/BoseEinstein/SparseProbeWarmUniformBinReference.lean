import BoseEinstein.SparseProbeRootInitialBinMajorant
import BoseEinstein.SparseProbeWarmActualBinMajorant

/-! One uniform Gaussian reference constant works for each reading of
a microscopic direct bridge bin. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 1200000 in
/-- The fixed anchor cell center can replace either of the pins that
varies with the old bath sample. The root-starting zero bin is included. -/
theorem exists_sparseProbePinnedBin_le_uniformReference {H M buffer : ℝ}
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hBuffer : 0 < buffer) :
    ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ (L : SideLength) {τ : ℝ}, 1 / 2 ≤ τ →
    ∀ (u v center : Point) (s t : Time) (hst : s ≤ t) (readAnchor : Bool),
      (t : ℝ) ≤ 1 / 2 → 0 < (t : ℝ) - (s : ℝ) → (t : ℝ) - (s : ℝ) ≤ 1 / 8 →
      (readAnchor = true → buffer ≤ τ * (s : ℝ)) →
      (∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * τ)) →
      (∀ j : Fin 3, |(if readAnchor then u j else v j) - center j| ≤ M) →
      let σ := Real.sqrt (2 * τ)
      let d := (t : ℝ) - (s : ℝ)
      let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
      let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
      let ref := if readAnchor then Bridge.mean center v s else Bridge.mean u center s
      Bridge.law.map (sparseProbePinnedBin L τ u v s t hst) ≤
        P • (sparseProbeReferenceBinRecord ref V D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord L) := by
  let PA := ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * (M ^ 2 / buffer) + 2 * H ^ 2)) ^ 3)
  let PR := ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * (2 * M ^ 2) + 2 * H ^ 2)) ^ 3)
  let P₀ := ENNReal.ofReal ((2 * Real.exp (H ^ 2)) ^ 3)
  let P := PA + PR + P₀
  have hSum : P ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩
  have hPA : PA ≤ P := (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
  have hPR : PR ≤ P := (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  have hP₀ : P₀ ≤ P := le_add_of_nonneg_left bot_le
  refine ⟨P, hSum, ?_⟩
  intro L τ hτ u v center s t hst readAnchor ht hd hWidth hDelay hPins hCell σ d V D ref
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
    · exact (sparseProbePhysicalDirectBin_rootCell_le_reference L hτ u v center s t hst hs ht hd hWidth hH hM
        hPins hCell).trans (hScale hPR)
    · have hs₀ : s = 0 := Subtype.ext (le_antisymm (not_lt.mp hs) s.property.1)
      subst s
      have ht₀ : (0 : ℝ) < (t : ℝ) := by
        change 0 < (t : ℝ) - 0 at hd
        simpa only [sub_zero] using hd
      have hInit := sparseProbePhysicalDirectInitialBin_le_reference L hτ₀ u v t hst ht₀ ht hH hPins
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
    exact (sparseProbePhysicalDirectBin_anchorCell_le_reference L hτ₀ u v center s t hst hs ht hd hWidth
      hH hM hBuffer hDelayed hPins hCell).trans (hScale hPA)

end
end BoseEinstein
