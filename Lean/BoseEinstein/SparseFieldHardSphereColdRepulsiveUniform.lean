import BoseEinstein.SparseFieldHardSphereColdRepulsive
import BoseEinstein.SparseFieldSmoothingClocks
import BoseEinstein.SparseFieldSmoothingGaussian

/-! Uniform repulsive smoothing in the hard-sphere dyadic regime. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 5600000 in
/-- One dyadic window and uniform smoothing constants for the actual hard-sphere repulsive sectors. -/
theorem exists_hardSphereColdRepulsiveGaussianBound {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
        (_hSectors : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T)
        {K μ : ℝ}, 1 ≤ K → K ^ 2 ≤ T.val⁻¹ → 4 * K < b.side.val → μ ≤ μ₀ / K ^ 2 →
        ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ᵐ x ∂volume, ContinuousAt w x) →
        ∀ {C : ℝ}, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ C) →
        let q := staticFieldSectorWeight b (.hardSphere a) T w (-1) μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T w (-1) x
        ∃ l : ℝ, K ^ 2 / 4 ≤ l ∧ l ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ (bath k) y := by
  obtain ⟨C₀, hC₀, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let G : ℝ := Real.exp (2 * μ₀)
  let H : ℝ := C₀ / (Real.sqrt (1 / 2)) ^ 3
  let B : ℝ := G * H
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨B, G, mul_nonneg hG hH, hG, ?_⟩
  intro b a T hSectors K μ hK hLong hSide hμ w hw hwc C hw₀ hwC q ρ
  have hK' : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨p, hlo, hup, _⟩ := exists_sparseFieldDyadicClock T hK' hLong
  let s := coldDyadicWindow T p
  let l := s / 2
  have hs : 0 < s := coldDyadicWindow_pos T p
  have hsl : s = l + l := (add_halves s).symm
  have hSlow : 1 / 2 ≤ s := by
    have hKsq : (1 : ℝ) ≤ K ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ K + 1 by positivity)]
    linarith only [hKsq, hlo, hsl]
  have hSupper : s ≤ 2 * K ^ 2 := by linarith only [hup, hsl]
  have hSside : s ≤ b.side.val ^ 2 := by
    refine hSupper.trans ((show 2 * K ^ 2 ≤ (4 * K) ^ 2 by nlinarith [sq_nonneg K]).trans ?_)
    exact pow_le_pow_left₀ (by positivity) hSide.le 2
  have hGaussian : freeTorusHeatKernel b.side s 0 0 ≤ ENNReal.ofReal H := by
    refine (hHeat b.side hs hSside 0 0).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hExp : Real.exp (-(torusDistance b.side 0 0) ^ 2 / (8 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hDen : (Real.sqrt (1 / 2)) ^ 3 ≤ (Real.sqrt s) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hSlow) 3
    calc
      _ ≤ C₀ / (Real.sqrt s) ^ 3 := mul_le_of_le_one_right (by positivity) hExp
      _ ≤ H := div_le_div_of_nonneg_left hC₀ (by positivity) hDen
  have hFugacity : ENNReal.ofReal (Real.exp (μ * s)) ≤ ENNReal.ofReal G := by
    have hφ : μ * s ≤ 2 * μ₀ := by
      calc
        _ ≤ (μ₀ / K ^ 2) * s := mul_le_mul_of_nonneg_right hμ hs.le
        _ ≤ (μ₀ / K ^ 2) * (2 * K ^ 2) := mul_le_mul_of_nonneg_left hSupper (by positivity)
        _ = _ := by field_simp [hK'.ne']
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hφ)
  refine ⟨l, hlo, hup, fun j ↦ ?_⟩
  by_cases hzero : j.val = 0
  · refine ⟨fun _ ↦ j, Eventually.of_forall fun x ↦ ?_⟩
    have hVac : ρ j x = 0 := by
      have hj : j = (0 : Fin (b.particles + 1)) := Fin.ext hzero
      subst j
      simp [ρ, canonicalStaticFieldCutOneBodyDensity, Box.withParticles]
    rw [hVac]
    exact zero_le
  · obtain ⟨m, hmval⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
    have hm : m + 1 ≤ b.particles := by omega
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    have hj : j = (⟨m + 1, by omega⟩ : Fin (b.particles + 1)) := Fin.ext hmval
    have hBound := ae_hardSphereColdRepulsiveWeightedOneBody_le_adjacentGaussian b hm a T p hSectors hw hwc hw₀ hwC μ
    change ∀ᵐ x ∂volume, ρ (⟨m + 1, by omega⟩ : Fin (b.particles + 1)) x ≤ _ at hBound
    rw [← hj] at hBound
    refine ⟨Fin.cases j (fun _ ↦ i), ?_⟩
    filter_upwards [hBound] with x hx
    let F := ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ j y
    let P := ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ i y
    change ρ j x ≤ ENNReal.ofReal (Real.exp (μ * s)) * (freeTorusHeatKernel b.side s 0 0 + F + P) at hx
    simp only [Fin.sum_univ_two, Fin.cases_zero]
    change ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G * (F + P)
    refine hx.trans (le_trans (mul_le_mul' hFugacity (add_le_add (add_le_add hGaussian le_rfl) le_rfl)) ?_)
    change ENNReal.ofReal G * (ENNReal.ofReal H + F + P) ≤ ENNReal.ofReal (G * H) + ENNReal.ofReal G * (F + P)
    rw [ENNReal.ofReal_mul hG, add_assoc (ENNReal.ofReal H) F P, mul_add]

end
end BoseEinstein
