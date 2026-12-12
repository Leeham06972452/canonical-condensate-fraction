import BoseEinstein.SparseProbePhysicalBridgeBinVectorMajorant

/-! Uniform Gaussian comparison constants on short arm intervals. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbeBridgeSingleBinSlope from BoseEinstein.SparseProbeBridgeSingleBinRegression

noncomputable section

private theorem sparseProbe_binReference_varianceBounds (s t : Time)
    (hs : (0 : ℝ) < (s : ℝ)) (ht : (t : ℝ) ≤ 1 / 2) (hd : 0 < (t : ℝ) - (s : ℝ))
    (hd₁ : (t : ℝ) - (s : ℝ) ≤ 1 / 8) {σ : ℝ} (hσ : 0 < σ) :
    let d := (t : ℝ) - (s : ℝ)
    let c := sparseProbeBridgeSingleBinSlope s t
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    0 < V ∧ 0 < D ∧ c ^ 2 * (8 * (D : ℝ)) ≤ (V : ℝ) ∧
      σ ^ 2 * (s : ℝ) / 2 ≤ (V : ℝ) ∧ σ ^ 2 * d / 2 ≤ (D : ℝ) := by
  intro d c V D
  have hDpos : 0 < d := hd
  have hDsmall : d ≤ 1 / 8 := hd₁
  have hGap : 0 < 1 - d := by linarith only [hDsmall]
  have hPin : 0 < 1 - (t : ℝ) := by linarith only [ht]
  have hS : (s : ℝ) ≤ 1 / 2 := by dsimp only [d] at hDpos; linarith only [hDpos, ht]
  have hV : (V : ℝ) = σ ^ 2 * ((s : ℝ) * (1 - (t : ℝ)) / (1 - d)) := by
    unfold V
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    rfl
  have hD : (D : ℝ) = σ ^ 2 * (d * (1 - d)) := by
    unfold D
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    rfl
  have hVar : 0 < (V : ℝ) := by rw [hV]; positivity
  have hInc : 0 < (D : ℝ) := by rw [hD]; positivity
  refine ⟨NNReal.coe_pos.mp hVar, NNReal.coe_pos.mp hInc, ?_, ?_, ?_⟩
  · have hMul : 8 * (s : ℝ) * d ≤ 1 - (t : ℝ) := by
      have h₁ : (s : ℝ) * (8 * d) ≤ (s : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hDsmall]) hs.le
      linarith only [h₁, hS, ht]
    have hEq : c ^ 2 * (8 * (D : ℝ)) =
        (σ ^ 2 * (s : ℝ)) * (8 * (s : ℝ) * d) / (1 - d) := by
      rw [hD]
      change (((s : ℝ) / (1 - d)) ^ 2) * (8 * (σ ^ 2 * (d * (1 - d)))) = _
      field_simp
    rw [hEq, hV, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hGap.le
    calc
      _ ≤ (σ ^ 2 * (s : ℝ)) * (1 - (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hMul (by positivity)
      _ = _ := by ring
  · rw [hV]
    have hNum : (s : ℝ) / 2 ≤ (s : ℝ) * (1 - (t : ℝ)) / (1 - d) := by
      apply (le_div_iff₀ hGap).mpr
      have h₁ := mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 by linarith only [hDpos])
        (show 0 ≤ (s : ℝ) / 2 by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - (t : ℝ) by linarith only [ht]) hs.le
      linarith only [h₁, h₂]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hNum (sq_nonneg _)
  · rw [hD, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by
      have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - d by linarith only [hDsmall]) hDpos.le
      linarith only [h]) (sq_nonneg _)

/-- A common deterministic center-error scale suffices for every pin
in a bounded family of short proposal intervals. -/
theorem sparseProbePhysicalDirectBin_le_reference_from_geometry
    (L : SideLength) {τ : ℝ} (hτ : 0 < τ) (u v center : Point)
    (s t : Time) (hst : s ≤ t) (hs : (0 : ℝ) < (s : ℝ)) (ht : (t : ℝ) ≤ 1 / 2)
    (hd : 0 < (t : ℝ) - (s : ℝ)) (hd₁ : (t : ℝ) - (s : ℝ) ≤ 1 / 8)
    {H E : ℝ} (_hH : 0 ≤ H) (hPins : ∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * τ))
    (hCenter : ∀ j : Fin 3,
      ((1 - (s : ℝ)) * u j + (s : ℝ) * v j - center j) ^ 2 ≤ E * ((2 * τ) * (s : ℝ) / 2)) :
    let σ := Real.sqrt (2 * τ)
    let d := (t : ℝ) - (s : ℝ)
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    Bridge.law.map (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime s t hst)) ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp (2 * E + 2 * H ^ 2)) ^ 3) •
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
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left
    ((sq_nonneg _).trans (hCenter 0)) (by positivity)
  exact sparseProbePhysicalDirectBin_le_reference L τ u v center s t hst hStart hLen (2 * E + 2 * H ^ 2)
    hV hD hSmall (fun j ↦ by
      let O := (1 - (s : ℝ)) * u j + (s : ℝ) * v j - center j
      let a := d * (v j - u j)
      have hR : O ^ 2 / (V : ℝ) ≤ E := (div_le_iff₀ hV₀).mpr (by
        rw [← hσ₂] at hCenter
        exact (hCenter j).trans (mul_le_mul_of_nonneg_left hLowV hE))
      have hP : (v j - u j) ^ 2 ≤ H ^ 2 * σ ^ 2 := by
        rw [← mul_pow, ← sq_abs (v j - u j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hPins j) _
      have hA : a ^ 2 / (2 * (D : ℝ)) ≤ H ^ 2 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * (D : ℝ))).mpr
        have h₁ := mul_le_mul_of_nonneg_left hP (sq_nonneg d)
        have h₂ : d ^ 2 ≤ d := by
          have hh : 0 ≤ d := hd.le
          have hd' : d ≤ 1 / 8 := hd₁
          nlinarith only [mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith only [hd']) hh]
        have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H ^ 2 * σ ^ 2 by positivity)
        have h₄ := mul_le_mul_of_nonneg_left hLowD (sq_nonneg H)
        unfold a
        rw [mul_pow]
        nlinarith only [h₁, h₃, h₄]
      have hCA : (c * a) ^ 2 / (V : ℝ) ≤ H ^ 2 / 4 := by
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
      linarith only [hQ, hR, hA, hCA, sq_nonneg H])

end
end BoseEinstein
