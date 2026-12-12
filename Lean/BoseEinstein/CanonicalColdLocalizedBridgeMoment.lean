import BoseEinstein.CanonicalColdMeshBridgeMoment
import BoseEinstein.CanonicalMarkedColdVisitMajorant
import BoseEinstein.CanonicalMarkedColdHeatMass
import BoseEinstein.DeletionTransportArmGaussian
import BoseEinstein.ShortCycleOccupationIntegral

/-! # Spatial localization of the full weighted incidence bridge test -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.FreeVisits
open scoped ENNReal Classical

open private setLIntegral_le_L2_mul_measure_rpow from BoseEinstein.SingletonPathLocalization
open private freeEndpoint_mul_lintegral_pinned_eq_weighted from BoseEinstein.CanonicalColdWeightedBridgeSplit

noncomputable section

set_option maxHeartbeats 1000000 in
private theorem bridgeEndpointKernel_scaledExpSub_le_visit_cauchy
    (b : Box) {t : ℝ} (ht : 0 < t) {A : Set (Torus b.side)} (hA : IsOpen A)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω)
    (hOff : ∀ ω ∉ coldArcVisit b.side A, F ω = 0) {z : ℝ} (hz₀ : 0 ≤ z) (hz : z ≤ 1)
    (e : LabelledEndpoints (b.withParticles 1)) :
    bridgeEndpointKernel (b.withParticles 1) t (fun ω ↦ ENNReal.ofReal (Real.exp (z * F ω) - 1)) e ≤
      ENNReal.ofReal z *
        (bridgeEndpointKernel (b.withParticles 1) t (fun ω ↦ ENNReal.ofReal (Real.exp (4 * F ω))) e) ^ (1 / 2 : ℝ) *
        (bridgeEndpointKernel (b.withParticles 1) t (coldArcVisitWeight b.side A 1) e) ^ (1 / 2 : ℝ) := by
  let C := b.withParticles 1
  let P := ConfigurationPath 1 b.side
  let V := coldArcVisit b.side A
  let g (ω : P) := ENNReal.ofReal (Real.exp (2 * F ω))
  let w (ω : P) := ENNReal.ofReal (Real.exp (z * F ω) - 1)
  let ν := bridgeEndpointKernel C t (fun _ ↦ 1) e • freePinnedPathLaw C t e
  have hK (f : P → ℝ≥0∞) (hf : Measurable f) :
      bridgeEndpointKernel C t f e = ∫⁻ ω, f ω ∂ν := by
    rw [lintegral_smul_measure, smul_eq_mul, freeEndpoint_mul_lintegral_pinned_eq_weighted C ht _ hf]
  have hg : Measurable g := ((hF.const_mul 2).exp).ennreal_ofReal
  have hw : Measurable w := ((hF.const_mul z).exp.sub_const 1).ennreal_ofReal
  have hV : MeasurableSet V := (isOpen_coldArcVisit b.side hA).measurableSet
  have hOn (ω : P) : w ω ≤ ENNReal.ofReal z * V.indicator g ω := by
    by_cases h : ω ∈ V
    · rw [indicator_of_mem h]
      have hFexp : F ω ≤ Real.exp (F ω) := by linarith only [Real.add_one_le_exp (F ω)]
      have hE := Real.exp_le_exp.mpr (mul_le_of_le_one_left (hF₀ ω) hz)
      refine (ofReal_exp_sub_one_le (z * F ω)).trans ?_
      rw [ENNReal.ofReal_mul hz₀, mul_assoc]
      apply mul_le_mul' le_rfl
      change ENNReal.ofReal (F ω) * ENNReal.ofReal (Real.exp (z * F ω)) ≤ g ω
      rw [← ENNReal.ofReal_mul (hF₀ ω)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul hFexp hE (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add, two_mul]
    · have hZero : F ω = 0 := hOff ω h
      simp [w, hZero]
  have hPow (ω : P) : g ω ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (4 * F ω)) := by
    change ENNReal.ofReal (Real.exp (2 * F ω)) ^ (2 : ℝ) = _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), pow_two, ← Real.exp_add]
    congr 2
    ring
  have hVote : ν V = bridgeEndpointKernel C t (coldArcVisitWeight b.side A 1) e := by
    rw [hK _ (measurable_coldArcVisitWeight b.side hA 1)]
    exact (lintegral_indicator_one hV).symm
  rw [hK w hw]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal z * V.indicator g ω ∂ν := lintegral_mono hOn
    _ = ENNReal.ofReal z * (∫⁻ ω in V, g ω ∂ν) := by
      rw [lintegral_const_mul _ (hg.indicator hV), lintegral_indicator hV]
    _ ≤ _ := by
      rw [mul_assoc, ← hVote, hK _ ((hF.const_mul 4).exp.ennreal_ofReal)]
      simp_rw [← hPow]
      exact mul_le_mul' le_rfl (setLIntegral_le_L2_mul_measure_rpow hV hg)

set_option maxHeartbeats 1000000 in
private theorem exists_freeTorusHeatKernel_rpow_half_le_broadened {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (L : SideLength), t ≤ L.val ^ 2 → ∀ x y : Torus L,
      (freeTorusHeatKernel L t x y) ^ (1 / 2 : ℝ) ≤ C * freeTorusHeatKernel L (4 * t) x y := by
  obtain ⟨D, hD, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let A := D / (Real.sqrt t) ^ 3
  let B := ((Real.sqrt (4 * Real.pi * (4 * t)))⁻¹) ^ 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨ENNReal.ofReal (A ^ (1 / 2 : ℝ) / B), ENNReal.ofReal_ne_top, ?_⟩
  intro L hL x y
  obtain ⟨v, _, hv, hLo⟩ := exists_deletionArmDirectGaussian_lift_le L (4 * t) x y
  let d := torusDistance L x y
  have ht' : 0 < 4 * t := by positivity
  have hL' : ENNReal.ofReal (B * Real.exp (-d ^ 2 / (16 * t))) ≤ freeTorusHeatKernel L (4 * t) x y := by
    rw [deletionArmDirectGaussian_eq ht', hv,
      show 4 * (4 * t) = 16 * t by ring] at hLo
    exact hLo
  have hU : freeTorusHeatKernel L t x y ≤ ENNReal.ofReal (A * Real.exp (-d ^ 2 / (8 * t))) :=
    hHeat L ht hL x y
  refine (ENNReal.rpow_le_rpow hU (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (by norm_num),
    Real.mul_rpow hA (Real.exp_nonneg _), ← Real.exp_mul,
    show -(d ^ 2) / (8 * t) * (1 / 2 : ℝ) = -(d ^ 2) / (16 * t) by ring]
  refine le_trans ?_ (mul_le_mul' le_rfl hL')
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hA _) hB.le), ← mul_assoc,
    div_mul_cancel₀ _ hB.ne']

set_option maxHeartbeats 1900000 in
/-- A bounded exponential bridge moment and an open-region support
condition imply a positive localized heat majorant with a factor linear
in the tilt. The physical heat time in the majorant is eight times the
arc duration. -/
theorem exists_bridgeEndpointKernel_scaledExpSub_le_localizedHeat {t : ℝ} (ht : 0 < t)
    {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C ≠ ∞ ∧ ∀ (b : Box), 2 * t ≤ b.side.val ^ 2 →
      ∀ {A : Set (Torus b.side)}, IsOpen A → ∀ (d : Torus b.side → ℝ), (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) →
      ∀ {F : ConfigurationPath 1 b.side → ℝ}, Measurable F → (∀ ω, 0 ≤ F ω) →
        (∀ ω ∉ coldArcVisit b.side A, F ω = 0) → ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 →
        ∀ e : LabelledEndpoints (b.withParticles 1),
          bridgeEndpointKernel (b.withParticles 1) t (fun ω ↦ ENNReal.ofReal (Real.exp (4 * F ω))) e ≤ M →
          bridgeEndpointKernel (b.withParticles 1) t (fun ω ↦ ENNReal.ofReal (Real.exp (z * F ω) - 1)) e ≤
            (ENNReal.ofReal z * C) * coldSingletonLocalizedHeatTest b (4 * t)
              (fun x ↦ Real.exp (-c * d x ^ 2 / t)) e := by
  obtain ⟨c, K, hc, hK, hVisit⟩ := exists_bridgeEndpointKernel_coldArcVisitWeight_le
  obtain ⟨D, hD, hHeat⟩ := exists_freeTorusHeatKernel_rpow_half_le_broadened (by positivity : 0 < 2 * t)
  let C := M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) * D
  have hc₀ (x : ℝ≥0∞) (hx : x ≠ ∞) : x ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  refine ⟨c, C, hc, ENNReal.mul_ne_top (ENNReal.mul_ne_top (hc₀ _ hM) (hc₀ _ hK.ne)) hD, ?_⟩
  intro b hL A hA d hd₀ hd F hF hF₀ hOff z hz₀ hz e hFmom
  let x := e.1 0
  let y := e.2 0
  let w (u : Torus b.side) := ENNReal.ofReal (Real.exp (-(c / 2) * d u ^ 2 / t))
  let U := coldSingletonLocalizedHeatTest b (4 * t) (fun u ↦ Real.exp (-c * d u ^ 2 / t))
  have hU : U e = w x * freeTorusHeatKernel b.side (4 * (2 * t)) x y * w y := by
    have hS (u : Torus b.side) : Real.sqrt (Real.exp (-c * d u ^ 2 / t)) = Real.exp (-(c / 2) * d u ^ 2 / t) := by
      rw [show -c * d u ^ 2 / t = (-(c / 2) * d u ^ 2 / t) * 2 by ring,
        Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_nonneg _)]
    unfold U coldSingletonLocalizedHeatTest
    rw [ofReal_coldLocalizedHeatKernel b.side (by positivity), hS, hS,
      show 4 * t + 4 * t = 4 * (2 * t) by ring]
  have hV := hVisit b ht hA d hd₀ hd 1 e
  rw [one_mul] at hV
  have hV' : bridgeEndpointKernel (b.withParticles 1) t (coldArcVisitWeight b.side A 1) e ≤
      K * (ENNReal.ofReal (Real.exp (-c * d x ^ 2 / t)) *
        freeTorusHeatKernel b.side (2 * t) x y * ENNReal.ofReal (Real.exp (-c * d y ^ 2 / t))) := by
    refine hV.trans_eq ?_
    have hS (u : Torus b.side) : Real.sqrt (Real.exp (-(2 * c) * d u ^ 2 / t)) =
        Real.exp (-c * d u ^ 2 / t) := by
      rw [show -(2 * c) * d u ^ 2 / t = (-c * d u ^ 2 / t) * 2 by ring,
        Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_nonneg _)]
    unfold coldSingletonLocalizedHeatTest
    rw [ofReal_coldLocalizedHeatKernel b.side ht, hS, hS, ← two_mul]
  have hHalf (u : Torus b.side) :
      (ENNReal.ofReal (Real.exp (-c * d u ^ 2 / t))) ^ (1 / 2 : ℝ) = w u := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul,
      show (-c * d u ^ 2 / t) * (1 / 2 : ℝ) = -(c / 2) * d u ^ 2 / t by ring]
  refine (bridgeEndpointKernel_scaledExpSub_le_visit_cauchy b ht hA hF hF₀ hOff hz₀ hz e).trans ?_
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hFmom (by norm_num)))
    (ENNReal.rpow_le_rpow hV' (by norm_num))).trans ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hHalf]
  change _ ≤ (ENNReal.ofReal z * C) * U e
  rw [hU]
  have hG := mul_le_mul' (mul_le_mul' (le_rfl (a := w x)) (hHeat b.side hL x y)) (le_rfl (a := w y))
  exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl hG)).trans_eq (by dsimp only [C]; ac_rfl)

end
end BoseEinstein
