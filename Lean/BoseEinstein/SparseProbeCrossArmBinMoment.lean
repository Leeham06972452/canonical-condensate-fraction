import BoseEinstein.SparseProbeCrossArmBinContact

/-! The bin-scale cubic estimate for independent replacement arms. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbe_contactRadius_cube_le from BoseEinstein.SparseProbeSameArmBinMoment
open private μ₃ from BoseEinstein.SparseProbeCrossArmBinContact

noncomputable section

private theorem lintegral_sparseProbeCrossArmRadius_cube_le (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w)
    (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (hSize : (v : ℝ) - (s : ℝ) = (w : ℝ) - (t : ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    let X (ω : (Fin 3 → Noise) × (Fin 3 → Noise)) (j : Fin 3) := ‖sparseProbeBridgeBinPath s v hsv (ω.1 j)‖
    let Y (ω : (Fin 3 → Noise) × (Fin 3 → Noise)) (j : Fin 3) := ‖sparseProbeBridgeBinPath t w htw (ω.2 j)‖
    (∫⁻ ω, ENNReal.ofReal ((r + ∑ j, (X ω j + Y ω j)) ^ 3) ∂μ₃.prod μ₃) ≤
      ENNReal.ofReal (8 * r ^ 3 + (4096 * 6) * (8 * (Real.sqrt ((v : ℝ) - (s : ℝ))) ^ 3 * normCubeMean)) := by
  intro X Y
  let A := 8 * (Real.sqrt ((v : ℝ) - (s : ℝ))) ^ 3 * normCubeMean
  have hA : 0 ≤ A := by unfold A normCubeMean; positivity
  let G (j : Fin 3) (ω : (Fin 3 → Noise) × (Fin 3 → Noise)) :=
    ENNReal.ofReal (X ω j ^ 3) + ENNReal.ofReal (Y ω j ^ 3)
  have hPres₁ (j : Fin 3) : MeasurePreserving
      (fun ω : (Fin 3 → Noise) × (Fin 3 → Noise) ↦ ω.1 j) (μ₃.prod μ₃) law :=
    (measurePreserving_eval (fun _ : Fin 3 ↦ law) j).comp measurePreserving_fst
  have hPres₂ (j : Fin 3) : MeasurePreserving
      (fun ω : (Fin 3 → Noise) × (Fin 3 → Noise) ↦ ω.2 j) (μ₃.prod μ₃) law :=
    (measurePreserving_eval (fun _ : Fin 3 ↦ law) j).comp measurePreserving_snd
  have hx := ((measurable_sparseProbeBridgeBinPath s v hsv).norm.pow_const 3).ennreal_ofReal
  have hy := ((measurable_sparseProbeBridgeBinPath t w htw).norm.pow_const 3).ennreal_ofReal
  have hX (j : Fin 3) : Measurable (fun ω ↦ ENNReal.ofReal (X ω j ^ 3)) := hx.comp (hPres₁ j).measurable
  have hY (j : Fin 3) : Measurable (fun ω ↦ ENNReal.ofReal (Y ω j ^ 3)) := hy.comp (hPres₂ j).measurable
  have hG (j : Fin 3) : Measurable (G j) := (hX j).add (hY j)
  have hBound (j : Fin 3) : (∫⁻ ω, G j ω ∂μ₃.prod μ₃) ≤ ENNReal.ofReal A + ENNReal.ofReal A := by
    unfold G
    rw [lintegral_add_left (hX j)]
    apply add_le_add
    · exact ((hPres₁ j).lintegral_comp hx).trans_le (lintegral_sparseProbeBridgeBinPath_cube_le s v hsv hs)
    · refine ((hPres₂ j).lintegral_comp hy).trans_le
        ((lintegral_sparseProbeBridgeBinPath_cube_le t w htw ht).trans_eq ?_)
      rw [← hSize]
  have hCount : (∑ j : Fin 3, ∫⁻ ω, G j ω ∂μ₃.prod μ₃) ≤ ENNReal.ofReal (6 * A) := by
    refine (Finset.sum_le_sum fun j _ ↦ hBound j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_add hA hA,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (8 * r ^ 3) + ENNReal.ofReal 4096 * ∑ j, G j ω ∂μ₃.prod μ₃ := by
      apply lintegral_mono
      intro ω
      have h := sparseProbe_contactRadius_cube_le hr (X ω) (Y ω) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      have hx₀ (j : Fin 3) : 0 ≤ X ω j ^ 3 := pow_nonneg (norm_nonneg _) _
      have hy₀ (j : Fin 3) : 0 ≤ Y ω j ^ 3 := pow_nonneg (norm_nonneg _) _
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : 0 ≤ (4096 : ℝ)),
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ add_nonneg (hx₀ j) (hy₀ j))]
      simp only [G, ENNReal.ofReal_add (hx₀ _) (hy₀ _)]
    _ = ENNReal.ofReal (8 * r ^ 3) + ENNReal.ofReal 4096 * ∑ j, ∫⁻ ω, G j ω ∂μ₃.prod μ₃ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun j _ ↦ hG j)]
    _ ≤ ENNReal.ofReal (8 * r ^ 3) + ENNReal.ofReal 4096 * ENNReal.ofReal (6 * A) :=
      add_le_add le_rfl (mul_le_mul' le_rfl hCount)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4096 : ℝ)), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

set_option maxHeartbeats 1000000 in
/-- The continuous two-arm bin contact cost has the same cubic scale as
the one-arm bound when the deterministic drift and contact radius are
bounded at the square-root bin scale. -/
theorem exists_sparseProbeCrossArmBinHit_cubic_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w),
      0 < (v : ℝ) - (s : ℝ) → (v : ℝ) - (s : ℝ) = (w : ℝ) - (t : ℝ) →
      (v : ℝ) - (s : ℝ) < 1 → ∀ (phase : Time → Time) {floor : ℝ}, 0 < floor →
      floor ≤ (s : ℝ) * (1 - (v : ℝ)) / (1 - ((v : ℝ) - (s : ℝ))) →
      ∀ (shift : Point) (drift : Time → Point) {D r : ℝ}, 0 ≤ D → 0 ≤ r →
      (∀ q, ‖drift q‖ ≤ D) → r + D ≤ R₀ * Real.sqrt ((v : ℝ) - (s : ℝ)) →
      (μ₃.prod μ₃) (sparseProbeCrossArmBinHit s v t w hsv htw phase shift drift r) ≤
        ENNReal.ofReal (C * (Real.sqrt ((v : ℝ) - (s : ℝ)) * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) := by
  let C := 8 * (8 * R₀ ^ 3 + (4096 * 6 * 8) * normCubeMean)
  have hMean : 0 ≤ normCubeMean := by unfold normCubeMean; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s v t w hsv htw hd hSize hd₁ phase floor hFloor hVar shift drift D r hD hr hDrift hR
  let d := (v : ℝ) - (s : ℝ)
  let g := (Real.sqrt (2 * Real.pi * floor))⁻¹
  have hdRoot : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hg : 0 ≤ g := by unfold g; positivity
  have hs : (s : ℝ) < 1 := by linarith only [hd, v.property.2]
  have ht : (t : ℝ) < 1 := by linarith only [hd, hSize, w.property.2]
  let X (ω : (Fin 3 → Noise) × (Fin 3 → Noise)) (j : Fin 3) := ‖sparseProbeBridgeBinPath s v hsv (ω.1 j)‖
  let Y (ω : (Fin 3 → Noise) × (Fin 3 → Noise)) (j : Fin 3) := ‖sparseProbeBridgeBinPath t w htw (ω.2 j)‖
  have hScale (ω : (Fin 3 → Noise) × (Fin 3 → Noise)) :
      ENNReal.ofReal ((2 * (r + D + ∑ j, (X ω j + Y ω j)) * g) ^ 3) =
        ENNReal.ofReal ((2 * g) ^ 3) * ENNReal.ofReal ((r + D + ∑ j, (X ω j + Y ω j)) ^ 3) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (sparseProbe_crossArmBinHit_le s v t w hsv htw hd₁ phase hFloor hVar shift drift hD hr hDrift).trans ?_
  change (∫⁻ ω, ENNReal.ofReal ((2 * (r + D + ∑ j, (X ω j + Y ω j)) * g) ^ 3) ∂μ₃.prod μ₃) ≤ _
  simp_rw [hScale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (lintegral_sparseProbeCrossArmRadius_cube_le s v t w hsv htw hs ht hSize
    (add_nonneg hr hD))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 * g) ^ 3 * (8 * (R₀ * Real.sqrt d) ^ 3 + (4096 * 6) * (8 * (Real.sqrt d) ^ 3 * normCubeMean)) := by
      gcongr
    _ = C * (Real.sqrt d * g) ^ 3 := by dsimp only [C]; ring

end
end BoseEinstein
