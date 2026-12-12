import BoseEinstein.SparseProbeSameArmBinContact
import OAI.Analysis.HardSphere.Bridges.BridgeHighMoment

/-! The cubic per-bin contact scale for actual continuous same-arm paths. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

private theorem sparseProbeBridgeBinPath_eq_incrementMap (u v : Time) (huv : u ≤ v) (hu₁ : (u : ℝ) < 1) :
    ∃ η : Time, (1 - (u : ℝ)) * (η : ℝ) = (v : ℝ) - (u : ℝ) ∧
      ∀ ω : Noise, sparseProbeBridgeBinPath u v huv ω = incrementMap u η (bridge ω) := by
  let η : Time := ⟨((v : ℝ) - (u : ℝ)) / (1 - (u : ℝ)),
    ⟨div_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr u.property.2),
      (div_le_one (sub_pos.mpr hu₁)).mpr (by linarith only [v.property.2])⟩⟩
  have hη : (1 - (u : ℝ)) * (η : ℝ) = (v : ℝ) - (u : ℝ) := by
    dsimp only [η]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_pos.mpr hu₁).ne']
  refine ⟨η, hη, fun ω ↦ ?_⟩
  ext q
  have hTime : sparseProbeBridgeBinTime u v huv q = suffixTime u (prefixTime η q) := by
    apply Subtype.ext
    change (1 - (q : ℝ)) * (u : ℝ) + (q : ℝ) * (v : ℝ) =
      (u : ℝ) + (1 - (u : ℝ)) * ((η : ℝ) * (q : ℝ))
    rw [← mul_assoc, hη]
    ring
  simp only [sparseProbeBridgeBinPath, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.const_apply, incrementMap_apply, hTime]

/-- A bin increment path has a cubic maximum moment at the exact physical
bin width, with no cutoff or logarithmic loss. -/
theorem lintegral_sparseProbeBridgeBinPath_cube_le (u v : Time) (huv : u ≤ v) (hu₁ : (u : ℝ) < 1) :
    (∫⁻ ω, ENNReal.ofReal (‖sparseProbeBridgeBinPath u v huv ω‖ ^ 3) ∂law) ≤
      ENNReal.ofReal (8 * (Real.sqrt ((v : ℝ) - (u : ℝ))) ^ 3 * normCubeMean) := by
  obtain ⟨η, hη, hBin⟩ := sparseProbeBridgeBinPath_eq_incrementMap u v huv hu₁
  simp_rw [hBin]
  let G (f : C(Time, ℝ)) := ‖incrementMap u η f‖ ^ 3
  have hG : Measurable G := ((incrementMap u η).continuous.norm.pow 3).measurable
  have hInt : Integrable G bridgeLaw :=
    ((IsGaussian.memLp_id bridgeLaw 3 (by norm_num)).continuousLinearMap_comp (incrementMap u η)).integrable_norm_pow
      (by norm_num)
  change (∫⁻ ω, ENNReal.ofReal (G (bridge ω)) ∂law) ≤ _
  rw [← lintegral_map hG.ennreal_ofReal measurable_bridge]
  change (∫⁻ f, ENNReal.ofReal (G f) ∂bridgeLaw) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ by dsimp [G]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [G, hη] using increment_bridge_mean u η

private theorem sparseProbe_sum_three_cubes_le (x : Fin 3 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (∑ j : Fin 3, x j) ^ 3 ≤ 64 * ∑ j : Fin 3, x j ^ 3 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h₁ := loose_add_pow (hx 1) (hx 2) 3
  have h₂ := loose_add_pow (hx 0) (add_nonneg (hx 1) (hx 2)) 3
  have h₀ : 0 ≤ x 0 ^ 3 := pow_nonneg (hx 0) _
  norm_num only [Nat.reducePow, Nat.cast_ofNat] at h₁ h₂
  linarith only [h₁, h₂, h₀]

private theorem sparseProbe_contactRadius_cube_le {r : ℝ} (hr : 0 ≤ r)
    (x y : Fin 3 → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    (r + ∑ j : Fin 3, (x j + y j)) ^ 3 ≤ 8 * r ^ 3 + 4096 * ∑ j : Fin 3, (x j ^ 3 + y j ^ 3) := by
  let z (j : Fin 3) := x j + y j
  have hz (j : Fin 3) : 0 ≤ z j := add_nonneg (hx j) (hy j)
  have hzSum : 0 ≤ ∑ j : Fin 3, z j := Finset.sum_nonneg fun j _ ↦ hz j
  have h₁ := loose_add_pow hr hzSum 3
  have h₂ := sparseProbe_sum_three_cubes_le z hz
  have h₃ : (∑ j : Fin 3, z j ^ 3) ≤ 8 * ∑ j : Fin 3, (x j ^ 3 + y j ^ 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [z, show (2 : ℝ) ^ 3 = 8 by norm_num] using loose_add_pow (hx j) (hy j) 3
  change (r + ∑ j, z j) ^ 3 ≤ _
  norm_num only [Nat.reducePow, Nat.cast_ofNat] at h₁
  linarith only [h₁, h₂, h₃]

set_option maxHeartbeats 1200000 in
private theorem lintegral_sparseProbeContactRadius_cube_le (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁) (hs₁ : (s₀ : ℝ) < 1) (ht₁ : (t₀ : ℝ) < 1)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    let μ := Measure.pi (fun _ : Fin 3 ↦ law)
    let X (ω : Fin 3 → Noise) (j : Fin 3) := ‖sparseProbeBridgeBinPath s₀ s₁ hs (ω j)‖
    let Y (ω : Fin 3 → Noise) (j : Fin 3) := ‖sparseProbeBridgeBinPath t₀ t₁ ht (ω j)‖
    (∫⁻ ω, ENNReal.ofReal ((r + ∑ j, (X ω j + Y ω j)) ^ 3) ∂μ) ≤
      ENNReal.ofReal (8 * r ^ 3 + (4096 * 6) * (8 * (Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ))) ^ 3 * normCubeMean)) := by
  intro μ X Y
  let A := 8 * (Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ))) ^ 3 * normCubeMean
  have hA : 0 ≤ A := by
    unfold A normCubeMean
    positivity
  let G (j : Fin 3) (ω : Fin 3 → Noise) := ENNReal.ofReal (X ω j ^ 3) + ENNReal.ofReal (Y ω j ^ 3)
  have hX (j : Fin 3) : Measurable (fun ω ↦ ENNReal.ofReal (X ω j ^ 3)) :=
    (((measurable_sparseProbeBridgeBinPath s₀ s₁ hs).comp (measurable_pi_apply j)).norm.pow_const 3).ennreal_ofReal
  have hY (j : Fin 3) : Measurable (fun ω ↦ ENNReal.ofReal (Y ω j ^ 3)) :=
    (((measurable_sparseProbeBridgeBinPath t₀ t₁ ht).comp (measurable_pi_apply j)).norm.pow_const 3).ennreal_ofReal
  have hG (j : Fin 3) : Measurable (G j) := (hX j).add (hY j)
  have hBound (j : Fin 3) : (∫⁻ ω, G j ω ∂μ) ≤ ENNReal.ofReal A + ENNReal.ofReal A := by
    unfold G
    rw [lintegral_add_left (hX j)]
    apply add_le_add
    · have h := (measurePreserving_eval (fun _ : Fin 3 ↦ law) j).lintegral_comp
        ((measurable_sparseProbeBridgeBinPath s₀ s₁ hs).norm.pow_const 3).ennreal_ofReal
      exact h.trans_le (lintegral_sparseProbeBridgeBinPath_cube_le s₀ s₁ hs hs₁)
    · have h := (measurePreserving_eval (fun _ : Fin 3 ↦ law) j).lintegral_comp
        ((measurable_sparseProbeBridgeBinPath t₀ t₁ ht).norm.pow_const 3).ennreal_ofReal
      refine h.trans_le ((lintegral_sparseProbeBridgeBinPath_cube_le t₀ t₁ ht ht₁).trans_eq ?_)
      rw [← hSize]
  have hCount : (∑ j : Fin 3, ∫⁻ ω, G j ω ∂μ) ≤ ENNReal.ofReal (6 * A) := by
    refine (Finset.sum_le_sum fun j _ ↦ hBound j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_add hA hA,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (8 * r ^ 3) + ENNReal.ofReal 4096 * ∑ j, G j ω ∂μ := by
      apply lintegral_mono
      intro ω
      have h := sparseProbe_contactRadius_cube_le hr (X ω) (Y ω) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      have hx (j : Fin 3) : 0 ≤ X ω j ^ 3 := pow_nonneg (norm_nonneg _) _
      have hy (j : Fin 3) : 0 ≤ Y ω j ^ 3 := pow_nonneg (norm_nonneg _) _
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : 0 ≤ (4096 : ℝ)),
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ add_nonneg (hx j) (hy j))]
      simp only [G, ENNReal.ofReal_add (hx _) (hy _)]
    _ = ENNReal.ofReal (8 * r ^ 3) + ENNReal.ofReal 4096 * ∑ j, ∫⁻ ω, G j ω ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun j _ ↦ hG j)]
    _ ≤ ENNReal.ofReal (8 * r ^ 3) + ENNReal.ofReal 4096 * ENNReal.ofReal (6 * A) :=
      add_le_add le_rfl (mul_le_mul' le_rfl hCount)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4096 : ℝ)), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

set_option maxHeartbeats 1300000 in
/-- A continuous lifted same-bridge hit in two disjoint equal-duration bins
costs the bin length to the power `3/2` times the inverse variance factor.
The constant is uniform over the initial chord displacement. -/
theorem exists_sparseProbeSameArmBinHit_cubic_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (_hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁),
        0 < (s₁ : ℝ) - (s₀ : ℝ) → (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ) →
        (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2 →
        ∀ {floor : ℝ}, 0 < floor →
          floor ≤ ((t₀ : ℝ) - (s₀ : ℝ)) * (1 - ((t₀ : ℝ) - (s₀ : ℝ))) - ((s₁ : ℝ) - (s₀ : ℝ)) →
        ∀ (shift : Point) {r : ℝ}, 0 ≤ r → r ≤ R₀ * Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ)) →
        (Measure.pi fun _ : Fin 3 ↦ law) (sparseProbeSameArmBinHit s₀ s₁ t₀ t₁ hs ht shift r) ≤
          ENNReal.ofReal (C * ((Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ))) * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) := by
  let C := 8 * (8 * R₀ ^ 3 + (4096 * 6 * 8) * normCubeMean)
  have hMean : 0 ≤ normCubeMean := by unfold normCubeMean; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s₀ s₁ t₀ t₁ hs hst ht hd hSize hSmall floor hFloor hScale shift r hr hR
  let d := (s₁ : ℝ) - (s₀ : ℝ)
  let v := (Real.sqrt (2 * Real.pi * floor))⁻¹
  let μ := Measure.pi (fun _ : Fin 3 ↦ law)
  let P (ω : Fin 3 → Noise) (j : Fin 3) :=
    ‖sparseProbeBridgeBinPath s₀ s₁ hs (ω j)‖ + ‖sparseProbeBridgeBinPath t₀ t₁ ht (ω j)‖
  have hdRoot : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hs₁ : (s₀ : ℝ) < 1 := by linarith only [hd, s₁.property.2]
  have ht₁ : (t₀ : ℝ) < 1 := by linarith only [hd, hSize, t₁.property.2]
  have hIntegral := lintegral_sparseProbeContactRadius_cube_le s₀ s₁ t₀ t₁ hs ht hs₁ ht₁ hSize hr
  dsimp only at hIntegral
  have hRad (ω : Fin 3 → Noise) : 0 ≤ r + ∑ j, P ω j :=
    add_nonneg hr (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((2 * (r + ∑ j, P ω j) * v) ^ 3) ∂μ :=
      sparseProbe_sameArmBinHit_le s₀ s₁ t₀ t₁ hs hst ht hSize hSmall hFloor hScale shift hr
    _ = ENNReal.ofReal ((2 * v) ^ 3) * ∫⁻ ω, ENNReal.ofReal ((r + ∑ j, P ω j) ^ 3) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro ω
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal ((2 * v) ^ 3) *
        ENNReal.ofReal (8 * r ^ 3 + (4096 * 6) * (8 * (Real.sqrt d) ^ 3 * normCubeMean)) :=
      mul_le_mul' le_rfl hIntegral
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hPow := pow_le_pow_left₀ hr hR (3 : ℕ)
      have hMono := mul_le_mul_of_nonneg_left hPow (show 0 ≤ (2 * v) ^ 3 * 8 by positivity)
      dsimp only [C]
      change (2 * v) ^ 3 * (8 * r ^ 3 + (4096 * 6) * (8 * (Real.sqrt d) ^ 3 * normCubeMean)) ≤
        8 * (8 * R₀ ^ 3 + (4096 * 6 * 8) * normCubeMean) * (Real.sqrt d * v) ^ 3
      linarith only [hMono]

end
end BoseEinstein
