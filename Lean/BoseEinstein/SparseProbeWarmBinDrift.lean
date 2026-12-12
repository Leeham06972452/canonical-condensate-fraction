import BoseEinstein.SparseProbeWarmAlignedBinReference

/-! The Gaussian majorant pays only for drift within the current bin. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbeBridgeSingleBinSlope from BoseEinstein.SparseProbeBridgeSingleBinRegression
open private sparseProbe_binReference_varianceBounds from BoseEinstein.SparseProbeBridgeBinMajorantScales

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The majorant's drift exponent depends on `Δ * |v-u|²/(2τ)`.
This keeps the constant independent of the total pin separation in
units of the full bridge's standard deviation. -/
theorem sparseProbePinnedBin_le_reference_of_binDrift
    (L : SideLength) {τ : ℝ} (hτ : 0 < τ) (u v center : Point)
    (s t : Time) (hst : s ≤ t) (hs : (0 : ℝ) < (s : ℝ)) (ht : (t : ℝ) ≤ 1 / 2)
    (hd : 0 < (t : ℝ) - (s : ℝ)) (hd₁ : (t : ℝ) - (s : ℝ) ≤ 1 / 8)
    {W E : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hDrift : ∀ j : Fin 3, ((t : ℝ) - (s : ℝ)) * (v j - u j) ^ 2 ≤ (2 * τ) * W)
    (hCenter : ∀ j : Fin 3,
      ((1 - (s : ℝ)) * u j + (s : ℝ) * v j - center j) ^ 2 ≤ E * ((2 * τ) * (s : ℝ) / 2)) :
    let σ := Real.sqrt (2 * τ)
    let d := (t : ℝ) - (s : ℝ)
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    Bridge.law.map (sparseProbePinnedBin L τ u v s t hst) ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * E + 2 * W)) ^ 3) •
        (sparseProbeReferenceBinRecord center V D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord L) := by
  intro σ d V D
  let c := sparseProbeBridgeSingleBinSlope s t
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσ₂ : σ ^ 2 = 2 * τ := Real.sq_sqrt (by positivity)
  have hStart : (s : ℝ) < 1 := by linarith only [hd, ht]
  have hLen : (t : ℝ) - (s : ℝ) < 1 := by linarith only [hd₁]
  obtain ⟨hV, hD, hSmall, hLowV, hLowD⟩ := sparseProbe_binReference_varianceBounds s t hs ht hd hd₁ hσ
  change 0 < V at hV
  change 0 < D at hD
  change c ^ 2 * (8 * (D : ℝ)) ≤ (V : ℝ) at hSmall
  change σ ^ 2 * (s : ℝ) / 2 ≤ (V : ℝ) at hLowV
  change σ ^ 2 * d / 2 ≤ (D : ℝ) at hLowD
  have hV₀ : 0 < (V : ℝ) := NNReal.coe_pos.mpr hV
  have hD₀ : 0 < (D : ℝ) := NNReal.coe_pos.mpr hD
  exact sparseProbePhysicalDirectBin_le_reference L τ u v center s t hst hStart hLen (2 * E + 2 * W)
    hV hD hSmall (fun j ↦ by
      let O := (1 - (s : ℝ)) * u j + (s : ℝ) * v j - center j
      let a := d * (v j - u j)
      have hR : O ^ 2 / (V : ℝ) ≤ E := (div_le_iff₀ hV₀).mpr (by
        rw [← hσ₂] at hCenter
        exact (hCenter j).trans (mul_le_mul_of_nonneg_left hLowV hE))
      have hA : a ^ 2 / (2 * (D : ℝ)) ≤ W := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * (D : ℝ))).mpr
        have hP : d * (v j - u j) ^ 2 ≤ σ ^ 2 * W := by rw [hσ₂]; exact hDrift j
        have hP' := mul_le_mul_of_nonneg_left hP (show 0 ≤ d from hd.le)
        have hD' := mul_le_mul_of_nonneg_left hLowD hW
        unfold a
        rw [mul_pow]
        nlinarith only [hP', hD']
      have hCA : (c * a) ^ 2 / (V : ℝ) ≤ W / 4 := by
        have hRatio : c ^ 2 / (V : ℝ) ≤ 1 / (8 * (D : ℝ)) :=
          (div_le_div_iff₀ hV₀ (by positivity)).mpr (by simpa only [one_mul] using hSmall)
        have hProd := mul_le_mul_of_nonneg_right hRatio (sq_nonneg a)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← mul_pow] at hProd
        have hEq : a ^ 2 / (8 * (D : ℝ)) = (a ^ 2 / (2 * (D : ℝ))) / 4 := by rw [div_div]; ring
        rw [hEq] at hProd
        exact hProd.trans (div_le_div_of_nonneg_right hA (by norm_num))
      have hSq : (O + c * a) ^ 2 ≤ 2 * O ^ 2 + 2 * (c * a) ^ 2 := by
        nlinarith only [sq_nonneg (O - c * a)]
      have hQ := div_le_div_of_nonneg_right hSq hV₀.le
      rw [add_div, mul_div_assoc, mul_div_assoc] at hQ
      change (O + c * a) ^ 2 / (V : ℝ) + a ^ 2 / (2 * (D : ℝ)) ≤ _
      linarith only [hQ, hR, hA, hCA, hW])

end
end BoseEinstein
