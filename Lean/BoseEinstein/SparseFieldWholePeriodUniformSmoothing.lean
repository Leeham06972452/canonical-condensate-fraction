import BoseEinstein.SparseFieldWholePeriodDensitySmoothing
import BoseEinstein.SparseFieldWholePeriodThermalBound
import BoseEinstein.SparseFieldWholePeriodUniformKato
import BoseEinstein.SparseFieldSmoothingClocks

/-! Physical all-sector smoothing when the period is below the healing time. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2200000 in
/-- For periods shorter than the healing time, the actual weighted
one-body density of every signed-field sector satisfies a uniform
Gaussian convolution bound at one common whole-period clock. -/
theorem exists_wholePeriodSparseGaussianBound {D : ℝ≥0∞} (hD : D ≠ ∞) {ν M : ℝ} (hν : ν < 1) :
    ∃ gain > (0 : ℝ), ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature) (_hZ : 0 < interactionPartitionFunction b v T)
        {ι : Type*} [Fintype ι] (z : ι → Torus b.side) {r K ε μ : ℝ},
        1 ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → 4 * K < b.side.val → 0 < r → r ≤ K →
        0 ≤ ε → ε ≤ gain → 0 ≤ μ → μ * K ^ 2 ≤ M → SparseTorusGrowth b.side z r K D ν →
        ∀ (w : Torus b.side → ℝ), Measurable w →
          (∀ x, |w x| ≤ (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x) →
        let q := staticFieldSectorWeight b v T w (-1) μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
        ∃ l : ℝ, K ^ 2 / 2 ≤ l ∧ l ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ (bath k) y := by
  obtain ⟨gain, hGain, hKato⟩ :=
    exists_uniform_wholePeriodOneParticleFieldKernel_sparseEnvelope_le_two hD hν
  obtain ⟨A, hA, hReturn⟩ := exists_wholePeriodShortReturnCost_le_of_healingClock M
  let B := 4 * A
  let G := 4 * Real.exp (2 * M)
  refine ⟨gain, hGain, B, G, mul_nonneg (by norm_num) hA,
    mul_nonneg (by norm_num) (Real.exp_nonneg _), ?_⟩
  intro b v T hZ ι _ z r K ε μ hβ₁ hPeriod hSide hr hrK hε hεGain hμ hμK hGrowth w hw hDom q ρ
  have hK := hr.trans_le hrK
  obtain ⟨k, hk, hLo, hHi⟩ := exists_sparseFieldWholePeriodClock T hK hPeriod
  let l := (k : ℝ) * T.val⁻¹
  have hP : ((2 * k : ℕ) : ℝ) * T.val⁻¹ ≤ 2 * K ^ 2 := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hHi (by norm_num)
  have hHeat {s : ℝ} (hs : 0 < s) (hs' : s ≤ (2 * k : ℕ) * T.val⁻¹) (x y : Torus b.side) :
      wholePeriodOneParticleFieldKernel b.side s w (x, y) ≤ 2 * freeTorusHeatKernel b.side s x y :=
    hKato b.side z hr hrK hSide hε hεGain hGrowth w hw hDom hs
      (hs'.trans (hP.trans (by nlinarith only [sq_nonneg K]))) x y
  have hAbs (x : Torus b.side) : |w x| ≤ (ε / r ^ 2) * (Fintype.card ι : ℝ) := by
    have hE : sparseTorusEnvelopeReal b.side r z x ≤ (Fintype.card ι : ℝ) := by
      unfold sparseTorusEnvelopeReal
      calc
        _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hr.le)
        _ = _ := by simp
    exact (hDom x).trans (mul_le_mul_of_nonneg_left hE (div_nonneg hε (sq_nonneg _)))
  have hShort : (2 : ℝ≥0∞) * 2 * wholePeriodShortReturnCost b.side T μ (2 * k) ≤ ENNReal.ofReal B := by
    change _ ≤ ENNReal.ofReal (4 * A)
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat,
      show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
    exact mul_le_mul' le_rfl (hReturn b.side T hK hSide hβ₁ hHi hμ hμK)
  have hMu : μ * ((2 * k : ℕ) : ℝ) / T.val ≤ 2 * M := by
    rw [div_eq_mul_inv, mul_assoc]
    have h := mul_le_mul_of_nonneg_left hP hμ
    linarith only [h, hμK, show μ * (2 * K ^ 2) = 2 * (μ * K ^ 2) by ring]
  refine ⟨l, hLo, hHi, fun j ↦ ?_⟩
  let m : Fin (b.particles + 1) := ⟨j.val - 2 * k, (Nat.sub_le _ _).trans_lt j.isLt⟩
  let n := canonicalStaticFieldCutOneBodyDensity (b.withParticles m) v T w (-1)
  let a := ENNReal.ofReal (Real.exp (μ * ((2 * k : ℕ) : ℝ) / T.val))
  refine ⟨fun _ ↦ m, ?_⟩
  filter_upwards [ae_wholePeriod_sectorSmoothing b v T hZ j k hk hw hAbs μ 2 hHeat] with x hx
  change ρ j x ≤ (2 : ℝ≥0∞) * 2 * wholePeriodShortReturnCost b.side T μ (2 * k) +
    (if 2 * k < j.val then
      (a * ENNReal.ofReal (q m)) * ((2 : ℝ≥0∞) * 2 * ∫⁻ y, freeTorusHeatKernel b.side l x y * n y)
      else 0) at hx
  refine hx.trans (add_le_add hShort ?_)
  by_cases hj : 2 * k < j.val
  · rw [ite_eq_left hj]
    have hMass : ENNReal.ofReal (q m) * (∫⁻ y, freeTorusHeatKernel b.side l x y * n y) =
        ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ m y := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y ↦ by dsimp only [ρ, n]; ac_rfl
    calc
      _ = ((2 : ℝ≥0∞) * 2 * a) * (∫⁻ y, freeTorusHeatKernel b.side l x y * ρ m y) := by
        rw [← hMass]
        ac_rfl
      _ ≤ ENNReal.ofReal G * (∫⁻ y, freeTorusHeatKernel b.side l x y * ρ m y) := by
        have ha : a ≤ ENNReal.ofReal (Real.exp (2 * M)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hMu)
        change _ ≤ ENNReal.ofReal (4 * Real.exp (2 * M)) * _
        rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat,
          show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
        exact mul_le_mul' (mul_le_mul' le_rfl ha) le_rfl
      _ ≤ _ := by
        apply mul_le_mul' le_rfl
        rw [Fin.sum_univ_two]
        exact le_self_add
  · rw [ite_eq_right hj]
    exact zero_le

end
end BoseEinstein
