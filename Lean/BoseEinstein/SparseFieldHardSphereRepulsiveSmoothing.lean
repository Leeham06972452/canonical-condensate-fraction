import BoseEinstein.SparseFieldHardSphereColdRepulsiveUniform
import BoseEinstein.SparseFieldColdRepulsivePairing
import BoseEinstein.SparseFieldWholePeriodDensitySmoothing
import BoseEinstein.SparseFieldWholePeriodThermalBound

/-! Uniform smoothing of the physical hard-sphere sectors in a nonnegative field. -/
namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2600000 in
/-- Repulsive whole-period smoothing needs only the free heat kernel, since the signed
field factor on each of the removed arms is at most one. -/
theorem exists_wholePeriodRepulsiveGaussianBound (M : ℝ) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature)
        (_hZ : 0 < interactionPartitionFunction b v T) {K μ : ℝ},
        1 ≤ K → 1 ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → 4 * K < b.side.val →
        0 ≤ μ → μ * K ^ 2 ≤ M →
        ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
          ∀ {C : ℝ}, (∀ x, w x ≤ C) →
        let q := staticFieldSectorWeight b v T w (-1) μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
        ∃ l : ℝ, K ^ 2 / 2 ≤ l ∧ l ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ (bath k) y := by
  obtain ⟨B, hB, hReturn⟩ := exists_wholePeriodShortReturnCost_le_of_healingClock M
  let G := Real.exp (2 * M)
  refine ⟨B, G, hB, Real.exp_nonneg _, ?_⟩
  intro b v T hZ K μ hK hβ hPeriod hSide hμ hμK w hw hw₀ C hwC q ρ
  obtain ⟨k, hk, hLo, hHi⟩ := exists_sparseFieldWholePeriodClock T (zero_lt_one.trans_le hK) hPeriod
  let l := (k : ℝ) * T.val⁻¹
  have hAbs (x : Torus b.side) : |w x| ≤ C := (abs_of_nonneg (hw₀ x)).trans_le (hwC x)
  have hP : ((2 * k : ℕ) : ℝ) * T.val⁻¹ ≤ 2 * K ^ 2 := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hHi (by norm_num)
  have hHeat {s : ℝ} (hs : 0 < s) (_ : s ≤ (2 * k : ℕ) * T.val⁻¹) (x y : Torus b.side) :
      wholePeriodOneParticleFieldKernel b.side s w (x, y) ≤ (1 : ℝ≥0∞) * freeTorusHeatKernel b.side s x y := by
    rw [one_mul]
    exact wholePeriodOneParticleFieldKernel_le_free_of_nonneg b.side hs.le hw₀ x y
  have hMu : μ * ((2 * k : ℕ) : ℝ) / T.val ≤ 2 * M := by
    rw [div_eq_mul_inv, mul_assoc]
    have h := mul_le_mul_of_nonneg_left hP hμ
    linarith only [h, hμK, show μ * (2 * K ^ 2) = 2 * (μ * K ^ 2) by ring]
  refine ⟨l, hLo, hHi, fun j ↦ ?_⟩
  let m : Fin (b.particles + 1) := ⟨j.val - 2 * k, (Nat.sub_le _ _).trans_lt j.isLt⟩
  let n := canonicalStaticFieldCutOneBodyDensity (b.withParticles m) v T w (-1)
  let a := ENNReal.ofReal (Real.exp (μ * ((2 * k : ℕ) : ℝ) / T.val))
  refine ⟨fun _ ↦ m, ?_⟩
  filter_upwards [ae_wholePeriod_sectorSmoothing b v T hZ j k hk hw hAbs μ 1 hHeat] with x hx
  simp only [one_mul] at hx
  change ρ j x ≤ wholePeriodShortReturnCost b.side T μ (2 * k) +
    (if 2 * k < j.val then (a * ENNReal.ofReal (q m)) *
      (∫⁻ y, freeTorusHeatKernel b.side l x y * n y) else 0) at hx
  refine hx.trans (add_le_add (hReturn b.side T (zero_lt_one.trans_le hK) hSide hβ hHi hμ hμK) ?_)
  by_cases hj : 2 * k < j.val
  · rw [ite_eq_left hj, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hMass : (∫⁻ y, ENNReal.ofReal (q m) * (freeTorusHeatKernel b.side l x y * n y)) =
        ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ m y := by
      apply lintegral_congr
      intro y
      dsimp only [ρ, n]
      ac_rfl
    rw [hMass]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hMu)) ?_
    rw [Fin.sum_univ_two]
    exact le_self_add
  · rw [ite_eq_right hj]
    exact zero_le

set_option maxHeartbeats 2000000 in
/-- The hard-sphere density has one common healing-scale smoothing time for all
repulsively tilted sectors, whether the period is shorter or longer than the healing time. -/
theorem exists_hardSphereRepulsiveGaussianBound (M : ℝ) (hM : 0 ≤ M) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (a : SideLength) (T : Temperature)
        (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) {K μ : ℝ},
        1 ≤ K → 1 ≤ T.val⁻¹ → 4 * K < b.side.val → 0 ≤ μ → μ * K ^ 2 ≤ M →
        ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ᵐ x ∂volume, ContinuousAt w x) →
          (∀ x, 0 ≤ w x) → ∀ {C : ℝ}, (∀ x, w x ≤ C) →
        let q := staticFieldSectorWeight b (.hardSphere a) T w (-1) μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T w (-1) x
        ∃ l : ℝ, K ^ 2 / 4 ≤ l ∧ l ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ (bath k) y := by
  obtain ⟨B₁, G₁, hB₁, hG₁, hWhole⟩ := exists_wholePeriodRepulsiveGaussianBound M
  obtain ⟨B₂, G₂, hB₂, hG₂, hDyadic⟩ := exists_hardSphereColdRepulsiveGaussianBound hM
  refine ⟨max B₁ B₂, max G₁ G₂, hB₁.trans (le_max_left _ _), hG₁.trans (le_max_left _ _), ?_⟩
  intro b a T hZ K μ hK hβ hSide hμ hμK w hw hwc hw₀ C hwC q ρ
  by_cases hTime : T.val⁻¹ ≤ K ^ 2
  · obtain ⟨l, hlo, hhi, h⟩ := hWhole b (.hardSphere a) T hZ hK hβ hTime hSide hμ hμK hw hw₀ hwC
    refine ⟨l, by linarith only [hlo, sq_nonneg K], hhi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := h j
    exact ⟨bath, hbath.mono fun x hx ↦ hx.trans
      (add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl))⟩
  · have hPart (j : ℕ) (hj : j ≤ b.particles) :
        0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T :=
      wholePeriod_partition_pos_withParticles_le b (.hardSphere a) T hZ hj
    have hCharge : μ ≤ M / K ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hK))).2 hμK
    obtain ⟨l, hlo, hhi, h⟩ := hDyadic b a T hPart hK (le_of_not_ge hTime) hSide hCharge hw hwc hw₀ hwC
    refine ⟨l, hlo, hhi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := h j
    exact ⟨bath, hbath.mono fun x hx ↦ hx.trans
      (add_le_add (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))⟩

end
end BoseEinstein
