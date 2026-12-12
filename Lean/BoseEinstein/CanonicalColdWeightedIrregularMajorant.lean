import BoseEinstein.CanonicalColdIrregularBridgeTail
import BoseEinstein.CanonicalColdLocalizedMeshMajorant

/-! # A localized cold incidence majorant carrying the irregularity factor -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private setLIntegral_le_L2_mul_measure_rpow from BoseEinstein.SingletonPathLocalization
open private freeEndpoint_mul_lintegral_pinned_eq_weighted from BoseEinstein.CanonicalColdWeightedBridgeSplit
open private exists_freeTorusHeatKernel_rpow_half_le_broadened from BoseEinstein.CanonicalColdLocalizedBridgeMoment

noncomputable section

set_option maxHeartbeats 1300000 in
private theorem bridgeEndpointKernel_scaledExpSub_le_event_cauchy
    (b : Box) {s : ℝ} (hs : 0 < s) {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω)
    (hOff : ∀ ω ∉ E, F ω = 0) {z : ℝ} (hz₀ : 0 ≤ z) (hz : z ≤ 1)
    (e : LabelledEndpoints (b.withParticles 1)) :
    bridgeEndpointKernel (b.withParticles 1) s (fun ω ↦ ENNReal.ofReal (Real.exp (z * F ω) - 1)) e ≤
      ENNReal.ofReal z *
        (bridgeEndpointKernel (b.withParticles 1) s (fun ω ↦ ENNReal.ofReal (Real.exp (4 * F ω))) e) ^ (1 / 2 : ℝ) *
        (bridgeEndpointKernel (b.withParticles 1) s (E.indicator 1) e) ^ (1 / 2 : ℝ) := by
  let B := b.withParticles 1
  let P := ConfigurationPath 1 b.side
  let g (ω : P) := ENNReal.ofReal (Real.exp (2 * F ω))
  let w (ω : P) := ENNReal.ofReal (Real.exp (z * F ω) - 1)
  let ν := bridgeEndpointKernel B s (fun _ ↦ 1) e • freePinnedPathLaw B s e
  have hK (f : P → ℝ≥0∞) (hf : Measurable f) :
      bridgeEndpointKernel B s f e = ∫⁻ ω, f ω ∂ν := by
    rw [lintegral_smul_measure, smul_eq_mul, freeEndpoint_mul_lintegral_pinned_eq_weighted B hs _ hf]
  have hg : Measurable g := ((hF.const_mul 2).exp).ennreal_ofReal
  have hw : Measurable w := ((hF.const_mul z).exp.sub_const 1).ennreal_ofReal
  have hOn (ω : P) : w ω ≤ ENNReal.ofReal z * E.indicator g ω := by
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      have hFexp : F ω ≤ Real.exp (F ω) := by linarith only [Real.add_one_le_exp (F ω)]
      have hExp := Real.exp_le_exp.mpr (mul_le_of_le_one_left (hF₀ ω) hz)
      refine (ofReal_exp_sub_one_le (z * F ω)).trans ?_
      rw [ENNReal.ofReal_mul hz₀, mul_assoc]
      apply mul_le_mul' le_rfl
      change ENNReal.ofReal (F ω) * ENNReal.ofReal (Real.exp (z * F ω)) ≤ g ω
      rw [← ENNReal.ofReal_mul (hF₀ ω)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul hFexp hExp (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add, two_mul]
    · simp [w, hOff ω h]
  have hPow (ω : P) : g ω ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (4 * F ω)) := by
    change ENNReal.ofReal (Real.exp (2 * F ω)) ^ (2 : ℝ) = _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), pow_two, ← Real.exp_add]
    congr 2
    ring
  have hVote : ν E = bridgeEndpointKernel B s (E.indicator 1) e := by
    have hOne : Measurable (E.indicator (1 : P → ℝ≥0∞)) := measurable_const.indicator hE
    rw [hK _ hOne]
    exact (lintegral_indicator_one hE).symm
  rw [hK w hw]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal z * E.indicator g ω ∂ν := lintegral_mono hOn
    _ = ENNReal.ofReal z * (∫⁻ ω in E, g ω ∂ν) := by
      rw [lintegral_const_mul _ (hg.indicator hE), lintegral_indicator hE]
    _ ≤ _ := by
      rw [mul_assoc, ← hVote, hK _ ((hF.const_mul 4).exp.ennreal_ofReal)]
      simp_rw [← hPow]
      exact mul_le_mul' le_rfl (setLIntegral_le_L2_mul_measure_rpow hE hg)

private theorem coldLocalizedHeatTest_exp_rpow_half_le (b : Box) {s c : ℝ} (hs : 0 < s)
    (d : Torus b.side → ℝ) (e : LabelledEndpoints (b.withParticles 1)) (A : ℝ≥0∞)
    (hHeat : (freeTorusHeatKernel b.side (8 * s) (e.1 0) (e.2 0)) ^ (1 / 2 : ℝ) ≤
      A * freeTorusHeatKernel b.side (4 * (8 * s)) (e.1 0) (e.2 0)) :
    (coldSingletonLocalizedHeatTest b (4 * s) (fun x ↦ Real.exp (-c * d x ^ 2 / s)) e) ^ (1 / 2 : ℝ) ≤
      A * coldSingletonLocalizedHeatTest b (16 * s) (fun x ↦ Real.exp (-(c / 2) * d x ^ 2 / s)) e := by
  unfold coldSingletonLocalizedHeatTest
  rw [ofReal_coldLocalizedHeatKernel b.side (show 0 < 4 * s by positivity),
    ofReal_coldLocalizedHeatKernel b.side (show 0 < 16 * s by positivity),
    show 4 * s + 4 * s = 8 * s by ring, show 16 * s + 16 * s = 4 * (8 * s) by ring]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hExp (x : Torus b.side) :
      (ENNReal.ofReal (Real.sqrt (Real.exp (-c * d x ^ 2 / s)))) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (Real.exp (-(c / 2) * d x ^ 2 / s))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Real.exp_nonneg _), ← Real.exp_mul, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 2
    ring
  rw [hExp, hExp]
  exact (mul_le_mul' (mul_le_mul' le_rfl hHeat) le_rfl).trans_eq (by ac_rfl)

/-- The actual weighted irregularity bridge kernel has a localized heat
majorant with a linear tilt and the fourth root of the pinned exception. -/
theorem exists_bridgeEndpointKernel_scaledMeshIrregularWeight_le_localizedHeat
    {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ∃ (c c₀ : ℝ) (C M K : ℝ≥0∞), 0 < c ∧ 0 < c₀ ∧ C ≠ ∞ ∧ M ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ (b : Box), 8 * (t + t) ≤ b.side.val ^ 2 → ∀ {m : ℕ}, 0 < m →
        ∀ (S : Finset (Child m)) (center : Child m → Torus b.side),
        (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R : ℝ},
        2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m →
        ∀ {u : ℝ}, 0 < u → (∀ j, 2 * goodSiteOscillationTime u j ≤ t) →
        ∀ {A : Set (Torus b.side)}, IsOpen A →
        (∀ i ∈ S, ∀ x, torusDistance b.side (center i) x ≤ R → x ∈ A) →
        ∀ (d : Torus b.side → ℝ), (∀ x, 0 ≤ d x) →
        (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) →
        ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → ∀ e : LabelledEndpoints (b.withParticles 1),
          let E := goodSiteProjectedIrregular b.side (t + t) u
          let P := 2 * (K * (coldBridgeIrregularNoiseBound t u c₀ M false + coldBridgeIrregularNoiseBound t u c₀ M true))
          bridgeEndpointKernel (b.withParticles 1) (t + t)
            (fun ω ↦ ENNReal.ofReal (Real.exp (z * testedMeshVisitorWeight S center R q η E ω) - 1)) e ≤
              (ENNReal.ofReal z * C * P ^ (1 / 4 : ℝ)) * coldSingletonLocalizedHeatTest b (16 * (t + t))
                (fun x ↦ Real.exp (-c * d x ^ 2 / (t + t))) e := by
  obtain ⟨c, B, hc, hB, hSpatial⟩ := exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_localizedHeat ht hη
  obtain ⟨c₀, M, K, hc₀, hM, hK, hRare⟩ := exists_bridgeEndpointKernel_goodSiteProjectedIrregular_le ht
  obtain ⟨D, hD, hMoment⟩ := exists_uniform_bridgeEndpointKernel_meshVisitorExp_le ht
    (show 0 ≤ 4 * η by positivity)
  obtain ⟨H, hH, hHeat⟩ := exists_freeTorusHeatKernel_rpow_half_le_broadened
    (show 0 < 8 * (t + t) by positivity)
  let C := B ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) * H
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)) hH
  refine ⟨c / 2, c₀, C, M, K, by positivity, hc₀, hC, hM, hK, ?_⟩
  intro b hSide m hm S center hHome q R hRad u hu hτ A hA hCover d hd₀ hd z hz₀ hz e E P
  let s := t + t
  have hs : 0 < s := add_pos ht ht
  let F := testedMeshVisitorWeight S center R q η E
  let w (ω : ConfigurationPath 1 b.side) := ENNReal.ofReal (Real.exp (z * F ω) - 1)
  let U := coldSingletonLocalizedHeatTest b (4 * s) (fun x ↦ Real.exp (-c * d x ^ 2 / s))
  let μ := bridgeEndpointKernel (b.withParticles 1) s w e
  have hS : 2 * s ≤ b.side.val ^ 2 := (show 2 * s ≤ 8 * s by linarith).trans hSide
  have hT : t ≤ b.side.val ^ 2 := (show t ≤ 2 * s by dsimp only [s]; linarith).trans hS
  have hE : MeasurableSet E := measurableSet_goodSiteProjectedIrregular b.side s u
  have hF : Measurable F := measurable_testedMeshVisitorWeight S center R q η hE
  have hF₀ := testedMeshVisitorWeight_nonneg S center R q hη E
  have hOff : ∀ ω ∉ E, F ω = 0 := fun ω hω ↦ indicator_of_notMem hω _
  have h₁ : μ ≤ (ENNReal.ofReal z * B) * U e :=
    hSpatial b hS hm S center hHome q hRad hE hA hCover d hd₀ hd hz₀ hz e
  have hFD : bridgeEndpointKernel (b.withParticles 1) s
      (fun ω ↦ ENNReal.ofReal (Real.exp (4 * F ω))) e ≤ D := by
    have he (ω : ConfigurationPath 1 b.side) : 4 * F ω = testedMeshVisitorWeight S center R q (4 * η) E ω := by
      by_cases hω : ω ∈ E
      · simp only [F, testedMeshVisitorWeight, indicator_of_mem hω]
        ring
      · simp [F, testedMeshVisitorWeight, hω]
    simp_rw [he]
    exact hMoment b.side hm hT S center hHome q hRad E e
  have h₂ : μ ≤ ENNReal.ofReal z * D ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) :=
    (bridgeEndpointKernel_scaledExpSub_le_event_cauchy b hs hE hF hF₀ hOff hz₀ hz e).trans
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hFD (by norm_num)))
        (ENNReal.rpow_le_rpow (hRare b.side hT hu hτ e) (by norm_num)))
  have hμ : μ = μ ^ (1 / 2 : ℝ) * μ ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  refine hμ.le.trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow h₁ (by norm_num)) (ENNReal.rpow_le_rpow h₂ (by norm_num))).trans ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hBoth (v : ℝ≥0∞) : (v ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = v ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  simp only [hBoth]
  have hU := coldLocalizedHeatTest_exp_rpow_half_le b (c := c) hs d e H (hHeat b.side hSide (e.1 0) (e.2 0))
  refine (mul_le_mul' (mul_le_mul' le_rfl hU) le_rfl).trans_eq ?_
  dsimp only [C, s]
  rw [show ENNReal.ofReal z ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) *
      (H * coldSingletonLocalizedHeatTest b (16 * (t + t)) (fun x ↦ Real.exp (-(c / 2) * d x ^ 2 / (t + t))) e) *
      (ENNReal.ofReal z ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ)) =
    (ENNReal.ofReal z ^ (1 / 2 : ℝ) * ENNReal.ofReal z ^ (1 / 2 : ℝ)) *
      (B ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) * H) * P ^ (1 / 4 : ℝ) *
      coldSingletonLocalizedHeatTest b (16 * (t + t)) (fun x ↦ Real.exp (-(c / 2) * d x ^ 2 / (t + t))) e by ac_rfl]
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]

end
end BoseEinstein
