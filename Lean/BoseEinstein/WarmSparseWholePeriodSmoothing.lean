import BoseEinstein.SparseFieldWholePeriodUniformSmoothing

/-! Whole-period smoothing with an arbitrary positive lower bound on the period. -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped ENNReal
open private summable_longProbeUnitCycleWeight from BoseEinstein.LongProbeShortThermalLimit

noncomputable section

private theorem inverse_sqrt_cube_eq_longProbeUnitCycleWeight (n : ℕ) :
    ((Real.sqrt ((n : ℝ) + 1)) ^ 3)⁻¹ = longProbeUnitCycleWeight n := by
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [longProbeUnitCycleWeight, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn,
    Real.rpow_neg hn]
  norm_num

/-- At the whole-period healing cutoff the short-cycle return term is
bounded uniformly in the box, the number of removed legs and the period. -/
theorem exists_wholePeriodShortReturnCost_le_of_periodLowerBound (M : ℝ)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : SideLength) (T : Temperature) {K μ : ℝ} {k : ℕ},
      0 < K → 4 * K < L.val → β₀ ≤ T.val⁻¹ → (k : ℝ) * T.val⁻¹ ≤ K ^ 2 →
      0 ≤ μ → μ * K ^ 2 ≤ M →
      wholePeriodShortReturnCost L T μ (2 * k) ≤ ENNReal.ofReal B := by
  obtain ⟨H, hH, hKernel⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let H₀ := H / (Real.sqrt β₀) ^ 3
  have hH₀ : 0 ≤ H₀ := div_nonneg hH (by positivity)
  let D := Real.exp (2 * M) * H₀
  have hD : 0 ≤ D := mul_nonneg (Real.exp_nonneg _) hH₀
  have hWeight (n : ℕ) : 0 ≤ longProbeUnitCycleWeight n :=
    Real.rpow_nonneg (by positivity) _
  refine ⟨D * (∑' n, longProbeUnitCycleWeight n),
    mul_nonneg hD (tsum_nonneg hWeight), ?_⟩
  intro L T K μ k hK hSide hβ₁ hk hμ hμK
  unfold wholePeriodShortReturnCost
  calc
    _ ≤ ∑ n ∈ Finset.range (2 * k), ENNReal.ofReal (D * longProbeUnitCycleWeight n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n + 1 ≤ 2 * k := Finset.mem_range.mp hn
      let s : ℝ := ((n + 1 : ℕ) : ℝ) * T.val⁻¹
      have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
      have hs : 0 < s := mul_pos (by positivity) hβ
      have hsK : s ≤ 2 * K ^ 2 := calc
        _ ≤ ((2 * k : ℕ) : ℝ) * T.val⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hβ.le
        _ = 2 * ((k : ℝ) * T.val⁻¹) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (by norm_num)
      have hSL : s ≤ L.val ^ 2 := hsK.trans (by nlinarith only [hK, hSide, sq_nonneg (L.val - 4 * K)])
      have hNX : β₀ * ((n : ℝ) + 1) ≤ s := by
        dsimp only [s]
        push_cast
        exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hβ₁ (by positivity))
      have hCharge : μ * ((n + 1 : ℕ) : ℝ) / T.val ≤ 2 * M := by
        calc
          _ = μ * s := by simp only [s, div_eq_mul_inv, mul_assoc]
          _ ≤ μ * (2 * K ^ 2) := mul_le_mul_of_nonneg_left hsK hμ
          _ ≤ _ := by linarith only [hμK, show μ * (2 * K ^ 2) = 2 * (μ * K ^ 2) by ring]
      have hZero : torusDistance L 0 0 = 0 := by simp [torusDistance]
      have hFree := hKernel L hs hSL 0 0
      rw [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one] at hFree
      have hTherm : H / (Real.sqrt s) ^ 3 ≤ H₀ * longProbeUnitCycleWeight n := by
        calc
          _ ≤ H / (Real.sqrt (β₀ * ((n : ℝ) + 1))) ^ 3 :=
            div_le_div_of_nonneg_left hH (pow_pos (Real.sqrt_pos.2 (by positivity)) _)
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hNX) 3)
          _ = _ := by
            rw [Real.sqrt_mul hβ₀.le, mul_pow, ← inverse_sqrt_cube_eq_longProbeUnitCycleWeight]
            simp only [H₀, div_eq_mul_inv, mul_inv, mul_assoc]
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hCharge))
        (hFree.trans (ENNReal.ofReal_le_ofReal hTherm))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      dsimp only [D]
      ring
    _ = ENNReal.ofReal (∑ n ∈ Finset.range (2 * k), D * longProbeUnitCycleWeight n) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun n _ ↦ mul_nonneg hD (hWeight n)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (summable_longProbeUnitCycleWeight.sum_le_tsum _ (fun n _ ↦ hWeight n)) hD


set_option maxHeartbeats 2200000 in
/-- For periods shorter than the healing time, the actual weighted
one-body density of every signed-field sector satisfies a uniform
Gaussian convolution bound at one common whole-period clock. -/
theorem exists_wholePeriodSparseGaussianBound_of_periodLowerBound {D : ℝ≥0∞} (hD : D ≠ ∞) {ν M : ℝ} (hν : ν < 1)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ gain > (0 : ℝ), ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature) (_hZ : 0 < interactionPartitionFunction b v T)
        {ι : Type*} [Fintype ι] (z : ι → Torus b.side) {r K ε μ : ℝ},
        β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → 4 * K < b.side.val → 0 < r → r ≤ K →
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
  obtain ⟨A, hA, hReturn⟩ := exists_wholePeriodShortReturnCost_le_of_periodLowerBound M hβ₀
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
